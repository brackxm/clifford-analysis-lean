/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.FueterSce
public import CliffordAnalysis.Smooth.Euler
public import CliffordAnalysis.Spherical.Restriction

/-!
# Sommen's generalization of the Fueter–Sce theorem for smooth axial functions

Sommen's theorem [Som00, Theorem 1, p. 900] for smooth data: for odd `n = 2m + 1`, `Pₖ` a
homogeneous monogenic polynomial of degree `k` in the spatial variables, and an intrinsic
holomorphic `α + iβ` given through coefficients `a`, `b` as in `Axial/Basic.lean`
(`α(x₀, r) = a(x₀, r²)`, `β(x₀, r) = r b(x₀, r²)`),

`(∂₀ + D) Δ_{n+1}^{k+m} [(a(x₀, |x|²) + x b(x₀, |x|²)) Pₖ(x)] = 0`

on all of `ℝ^{n+1}` (`smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`), in
closed form `Δ_{n+1}^{k+m} [F Pₖ] = 4^{k+m} (k+m)! (∂_s^{k+m} a + x ∂_s^{k+m} b) Pₖ`
(`smoothCKLaplacian_iterate_smoothAxialMul_odd`).  At `k = 0`, `P₀ = 1` it is the Fueter–Sce
theorem of `Axial/FueterSce.lean`; `CK/Sommen.lean` is the polynomial form, for `f(z) = zʲ`.

## The argument

It is [Som00, §3, p. 901], run on the coefficient pair `(a, b)` as `Axial/FueterSce.lean` runs
Sce's.  The right factor enters only through two properties, so the Clifford side is proved for
any smooth monogenic `Q` with `E Q = λ Q` (`smoothEuler`, `λ` real), and `Pₖ` is the case `λ = k`:

* `∂₀` does not see `Q` (`smoothCKTimeDerivative_smoothAxialMul`);
* `D(F Q) = (D F) Q + ∑ᵢ eᵢ F ∂ᵢQ`, and with `eᵢ x = −2xᵢ − x eᵢ`, `D Q = 0` and `E Q = λ Q` the
  second sum is `−2λ b Q`: `D` acts on `(a, b)` by the formula of `smoothCKSpatialDirac_smoothAxial`
  with `n` replaced by `n + 2λ` (`smoothCKSpatialDirac_smoothAxialMul`) — [Som00, p. 901],
  `∂ₓ(ω g Pₖ) = −(∂_r g + (2k + m − 1)/r · g) Pₖ`;
* hence the Laplacian acts through the radial Laplacians of `Axial/FueterSce.lean` shifted by
  `2λ`: `Δ_{n+1}(F Q) = (L_{n+2λ} a + x L_{n+2λ+2} b) Q`
  (`smoothCKLaplacian_smoothAxialMul`), "the Laplace operator in `2k + m + 1` dimensions"
  of [Som00, p. 901];
* the weight-`ν` Cauchy–Riemann system of `Axial/FueterSce.lean` gives
  `(∂₀ + D)(F Q) = (ν − n − 2λ) b Q` (`smoothCKDirac_smoothAxialMul_of_axialCauchyRiemann`): weight
  `n + 2k` is Sommen's Vekua system of degree `k` [Som00, p. 900] and is monogenicity of `F Pₖ`;
* Sce's recursion of `Axial/FueterSce.lean` is reused verbatim at index `n + 2λ`: from weight
  `1` the pair `(∂_sʲ a, ∂_sʲ b)` has weight `1 + 2j`, which is `n + 2k` at `j = k + m`.

This is the smooth form of the polynomial file's key fact, that the degree-`k` constants in
dimension `n` are the degree-`0` constants in dimension `n + 2k`
(`positionPowerDiracConstant_eq_add_two_mul`): here it is the single constant `n + 2λ` in
`smoothCKSpatialDirac_smoothAxialMul`.

## Scope

All of `ℝ^{n+1}`, coefficients `C^∞` on `ℝ × ℝ` with the Cauchy–Riemann system on all of
`ℝ × ℝ`, and `Q` smooth on `ℝⁿ`; `Axial/FueterSceLocal.lean` has the version on axially
symmetric open sets.  The even-dimensional case, which [Som00, p. 900] expects, is not
formalized.
-/

@[expose] public section

open scoped BigOperators ContDiff

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Axial functions times a right factor -/

/-- **The axial function times a right factor**: `(a(x₀, |x|²) + x b(x₀, |x|²)) Q(x)`, with `Q` a
Clifford-valued function of the spatial variable.  For `Q` a homogeneous monogenic polynomial
`Pₖ` these are Sommen's generalized axial functions `(A + ωB) Pₖ` [Som00, p. 900]. -/
def smoothAxialMul (n : ℕ) (a b : ℝ × ℝ → ℝ) (Q : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  smoothAxial n a b p * Q p.2

theorem smoothAxialMul_apply (a b : ℝ × ℝ → ℝ) (Q : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) :
    smoothAxialMul n a b Q p =
      a (p.1, euclideanNormSq p.2) • Q p.2 +
        b (p.1, euclideanNormSq p.2) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * Q p.2) := by
  simp only [smoothAxialMul, smoothAxial, add_mul, smul_mul_assoc, one_mul]

/-- With the constant factor `1`, the axial function itself. -/
@[simp]
theorem smoothAxialMul_one (a b : ℝ × ℝ → ℝ) :
    smoothAxialMul n a b (fun _ => 1) = smoothAxial n a b := by
  funext p
  simp [smoothAxialMul]

/-- The value at `p` only depends on the coefficients at `(x₀, |x|²)`. -/
theorem smoothAxialMul_congr_apply {a b a' b' : ℝ × ℝ → ℝ}
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) {p : ℝ × EuclideanPoint n}
    (ha : a (p.1, euclideanNormSq p.2) = a' (p.1, euclideanNormSq p.2))
    (hb : b (p.1, euclideanNormSq p.2) = b' (p.1, euclideanNormSq p.2)) :
    smoothAxialMul n a b Q p = smoothAxialMul n a' b' Q p := by
  rw [smoothAxialMul_apply, smoothAxialMul_apply, ha, hb]

/-- Clifford multiplication, read on coordinates, preserves `C^k` regularity on a set. -/
theorem contDiffOn_euclideanCliffordCoordinateEquiv_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : WithTop ℕ∞} {s : Set E} {u v : E → EuclideanCliffordAlgebra n}
    (hu : ContDiffOn ℝ k (fun z => euclideanCliffordCoordinateEquiv n (u z)) s)
    (hv : ContDiffOn ℝ k (fun z => euclideanCliffordCoordinateEquiv n (v z)) s) :
    ContDiffOn ℝ k (fun z => euclideanCliffordCoordinateEquiv n (u z * v z)) s := by
  have h : (fun z => euclideanCliffordCoordinateEquiv n (u z * v z)) = fun z =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
        (euclideanCliffordCoordinateEquiv n (u z))) (euclideanCliffordCoordinateEquiv n (v z)) := by
    funext z
    simp only [LinearMap.coe_toContinuousLinearMap', cliffordCoordinateMul_apply]
  rw [h]
  exact ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))).contDiff.comp_contDiffOn
    hu).clm_apply hv

/-- Clifford multiplication, read on coordinates, preserves `C^k` regularity. -/
theorem contDiff_euclideanCliffordCoordinateEquiv_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : WithTop ℕ∞} {u v : E → EuclideanCliffordAlgebra n}
    (hu : ContDiff ℝ k (fun z => euclideanCliffordCoordinateEquiv n (u z)))
    (hv : ContDiff ℝ k (fun z => euclideanCliffordCoordinateEquiv n (v z))) :
    ContDiff ℝ k (fun z => euclideanCliffordCoordinateEquiv n (u z * v z)) := by
  rw [← contDiffOn_univ] at hu hv ⊢
  exact contDiffOn_euclideanCliffordCoordinateEquiv_mul hu hv

/-- `(a + x b) Q` is as smooth as `a`, `b` and `Q`, on all of `ℝ^{n+1}`. -/
theorem contDiff_ckCoordinates_smoothAxialMul {k : WithTop ℕ∞} {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ k (cliffordCoordinates Q)) :
    ContDiff ℝ k (ckCoordinates (smoothAxialMul n a b Q)) :=
  contDiff_euclideanCliffordCoordinateEquiv_mul (contDiff_ckCoordinates_smoothAxial ha hb)
    (hQ.comp contDiff_snd)

/-- The `C^∞` case of `contDiff_ckCoordinates_smoothAxialMul`. -/
theorem CKSmooth.smoothAxialMul {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : CliffordSmooth Q) :
    CKSmooth (smoothAxialMul n a b Q) :=
  contDiff_ckCoordinates_smoothAxialMul ha hb hQ

/-! ### The Vekua-type formulas with a right factor -/

/-- **`∂₀ (F Q) = (∂₀a + x ∂₀b) Q`**: `∂₀` does not see the spatial factor. -/
theorem smoothCKTimeDerivative_smoothAxialMul {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothCKTimeDerivative (smoothAxialMul n a b Q) =
      smoothAxialMul n (axialTimeDeriv a) (axialTimeDeriv b) Q := by
  funext p
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext s
  have hfun : (fun t : ℝ =>
      euclideanCliffordCoordinateEquiv n (smoothAxialMul n a b Q (t, p.2)) s) =
      fun t => a (t, euclideanNormSq p.2) * euclideanCliffordCoordinateEquiv n (Q p.2) s +
        b (t, euclideanNormSq p.2) * euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * Q p.2) s := by
    funext t
    simp [smoothAxialMul_apply, map_add, map_smul, smul_eq_mul]
  have hd : HasDerivAt (fun t : ℝ => a (t, euclideanNormSq p.2) *
        euclideanCliffordCoordinateEquiv n (Q p.2) s +
      b (t, euclideanNormSq p.2) * euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * Q p.2) s)
      (axialTimeDeriv a (p.1, euclideanNormSq p.2) * euclideanCliffordCoordinateEquiv n (Q p.2) s +
        axialTimeDeriv b (p.1, euclideanNormSq p.2) * euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * Q p.2) s) p.1 :=
    ((hasDerivAt_axialTimeDeriv (ha _)).mul_const _).add
      ((hasDerivAt_axialTimeDeriv (hb _)).mul_const _)
  rw [hfun, hd.deriv]
  simp [smoothAxialMul_apply, map_add, map_smul, smul_eq_mul]

/-- **`D (F Q) = ((−(n + 2λ) b − 2s ∂_s b) + x · 2 ∂_s a) Q`** for `Q` smooth monogenic with
`E Q = λ Q`: the formula of `smoothCKSpatialDirac_smoothAxial` with `n` replaced by `n + 2λ`.
For `Q = Pₖ` this is [Som00, p. 901], `∂ₓ(ω g Pₖ) = −(∂_r g + (2k + m − 1)/r · g) Pₖ`, read with
`g = r b` and `m = n`. -/
theorem smoothCKSpatialDirac_smoothAxialMul {lam : ℝ} {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    smoothCKSpatialDirac (smoothAxialMul n a b Q) =
      smoothAxialMul n (fun q => -(((n : ℝ) + 2 * lam) * b q) - 2 * q.2 * axialRadialDeriv b q)
        (fun q => 2 * axialRadialDeriv a q) Q := by
  have ha1 : Differentiable ℝ a := ha.differentiable one_ne_zero
  have hb1 : Differentiable ℝ b := hb.differentiable one_ne_zero
  funext p
  obtain ⟨t, x⟩ := p
  have hF : DifferentiableAt ℝ (cliffordCoordinates fun y => smoothAxial n a b (t, y)) x :=
    ((cliffordContDiff_smoothAxial_slice (k := 1) (n := n) (by exact_mod_cast ha)
      (by exact_mod_cast hb) t).differentiable one_ne_zero) x
  have hQd : DifferentiableAt ℝ (cliffordCoordinates Q) x :=
    (hQ.1.differentiable (by simp)) x
  have hD := congrFun (smoothCKSpatialDirac_smoothAxial (n := n) ha1 hb1) (t, x)
  simp only [smoothCKSpatialDirac] at hD
  simp only [smoothCKSpatialDirac, smoothAxialMul]
  set e := fun i : Fin n => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)
    with he
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x with hX
  set A := a (t, euclideanNormSq x)
  set B := b (t, euclideanNormSq x)
  have hFx : smoothAxial n a b (t, x) = A • (1 : EuclideanCliffordAlgebra n) + B • X := rfl
  have hterm : ∀ i, e i • smoothPartial i (fun y => smoothAxial n a b (t, y) * Q y) x =
      (e i • smoothPartial i (fun y => smoothAxial n a b (t, y)) x) * Q x +
        (A • (e i • smoothPartial i Q x) +
          B • ((-2 * x i) • smoothPartial i Q x - X * (e i • smoothPartial i Q x))) := by
    intro i
    have hsw : e i * X = algebraMap ℝ (EuclideanCliffordAlgebra n) (-2 * x i) - X * e i := by
      rw [← ι_standardBasisVector_mul_ι_add x i]
      abel
    rw [smoothPartial_mul_apply i hF hQd, hFx]
    simp only [smul_eq_mul, mul_add, add_mul, ← mul_assoc, mul_smul_comm, smul_mul_assoc,
      hsw, sub_mul, Algebra.algebraMap_eq_smul_one, one_mul]
  have hDQ : ∑ i, e i • smoothPartial i Q x = 0 := congrFun hQ.2 x
  have hEQ : ∑ i, x i • smoothPartial i Q x = lam • Q x := hE x
  simp only [smoothDirac] at hD ⊢
  have h2 : ∑ i, (-2 * x i) • smoothPartial i Q x = (-2 * lam) • Q x := by
    simp only [mul_smul, ← Finset.smul_sum, hEQ]
  have h3 : ∑ i, B • ((-2 * x i) • smoothPartial i Q x - X * (e i • smoothPartial i Q x)) =
      B • ((-2 * lam) • Q x) := by
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hDQ, h2, mul_zero, sub_zero]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul, hD,
    Finset.sum_add_distrib, ← Finset.smul_sum, hDQ, h3]
  simp only [smoothAxial, add_mul, smul_mul_assoc, one_mul, smul_zero, zero_add]
  module

/-- **`(∂₀ + D)(F Q) = ((∂₀a − (n + 2λ) b − 2s ∂_s b) + x (∂₀b + 2 ∂_s a)) Q`.** -/
theorem smoothCKDirac_smoothAxialMul {lam : ℝ} {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    smoothCKDirac (smoothAxialMul n a b Q) =
      smoothAxialMul n
        (fun q => axialTimeDeriv a q - ((n : ℝ) + 2 * lam) * b q - 2 * q.2 * axialRadialDeriv b q)
        (fun q => axialTimeDeriv b q + 2 * axialRadialDeriv a q) Q := by
  funext p
  rw [smoothCKDirac, smoothCKTimeDerivative_smoothAxialMul (ha.differentiable one_ne_zero)
    (hb.differentiable one_ne_zero), smoothCKSpatialDirac_smoothAxialMul ha hb hQ hE]
  simp only [smoothAxialMul_apply]
  module

/-- **`Δ_{n+1}(F Q) = (L_{n+2λ} a + x L_{n+2λ+2} b) Q`** for `C²` coefficients and `Q` smooth
monogenic with `E Q = λ Q`: on `F Pₖ` the Laplacian of `ℝ^{n+1}` acts as the axial Laplacian of
`ℝ^{n+2k+1}` [Som00, p. 901]. -/
theorem smoothCKLaplacian_smoothAxialMul {lam : ℝ} {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    smoothCKLaplacian (smoothAxialMul n a b Q) =
      smoothAxialMul n (axialRadialLaplacian ((n : ℝ) + 2 * lam) a)
        (axialRadialLaplacian ((n : ℝ) + 2 * lam + 2) b) Q := by
  have ha1 : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hb1 : Differentiable ℝ b := hb.differentiable (by norm_num)
  have ha1' : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hb1' : ContDiff ℝ 1 b := hb.of_le (by norm_num)
  have hTa : Differentiable ℝ (axialTimeDeriv a) :=
    (contDiff_axialTimeDeriv (m := 1) ha (by norm_num)).differentiable (by norm_num)
  have hTb : Differentiable ℝ (axialTimeDeriv b) :=
    (contDiff_axialTimeDeriv (m := 1) hb (by norm_num)).differentiable (by norm_num)
  have hRa1 : ContDiff ℝ 1 (axialRadialDeriv a) :=
    contDiff_axialRadialDeriv (m := 1) ha (by norm_num)
  have hRb1 : ContDiff ℝ 1 (axialRadialDeriv b) :=
    contDiff_axialRadialDeriv (m := 1) hb (by norm_num)
  have hRa : Differentiable ℝ (axialRadialDeriv a) := hRa1.differentiable one_ne_zero
  have hRb : Differentiable ℝ (axialRadialDeriv b) := hRb1.differentiable one_ne_zero
  set ν : ℝ := (n : ℝ) + 2 * lam with hν
  -- the coefficients of `D (F Q)`
  set a' : ℝ × ℝ → ℝ := fun q => -(ν * b q) - 2 * q.2 * axialRadialDeriv b q with ha'
  set b' : ℝ × ℝ → ℝ := fun q => 2 * axialRadialDeriv a q with hb'
  have ha'c : ContDiff ℝ 1 a' :=
    (contDiff_const.mul hb1').neg.sub ((contDiff_const.mul contDiff_snd).mul hRb1)
  have hb'c : ContDiff ℝ 1 b' := contDiff_const.mul hRa1
  have hRa' : ∀ q : ℝ × ℝ, axialRadialDeriv a' q =
      -(ν * axialRadialDeriv b q) - 2 * axialRadialDeriv b q -
        2 * q.2 * axialRadialDeriv (axialRadialDeriv b) q := by
    rintro ⟨t, s⟩
    refine axialRadialDeriv_eq_of_hasDerivAt (ha'c.differentiable one_ne_zero _) ?_
    have h := (((hasDerivAt_axialRadialDeriv (hb1 (t, s))).const_mul ν).neg).sub
      (((hasDerivAt_id s).const_mul (2 : ℝ)).mul (hasDerivAt_axialRadialDeriv (hRb (t, s))))
    convert h using 1
    · funext y
      simp only [ha', Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, id]
    · simp only [id]
      ring
  have hRb' : ∀ q : ℝ × ℝ, axialRadialDeriv b' q =
      2 * axialRadialDeriv (axialRadialDeriv a) q := by
    rintro ⟨t, s⟩
    exact axialRadialDeriv_eq_of_hasDerivAt (hb'c.differentiable one_ne_zero _)
      ((hasDerivAt_axialRadialDeriv (hRa (t, s))).const_mul (2 : ℝ))
  funext p
  obtain ⟨t, x⟩ := p
  have hslice : CliffordContDiff 2 (fun y => smoothAxialMul n a b Q (t, y)) :=
    contDiff_euclideanCliffordCoordinateEquiv_mul
      (cliffordContDiff_smoothAxial_slice (k := 2) (n := n) (by exact_mod_cast ha)
        (by exact_mod_cast hb) t)
      (hQ.1.of_le (by norm_num))
  have hDD : smoothLaplacian (fun y => smoothAxialMul n a b Q (t, y)) x =
      -smoothDirac (smoothDirac fun y => smoothAxialMul n a b Q (t, y)) x := by
    rw [smoothDirac_sq_of_cliffordContDiff hslice, Pi.neg_apply, neg_neg]
  have hD1 : smoothDirac (fun y => smoothAxialMul n a b Q (t, y)) =
      fun y => smoothAxialMul n a' b' Q (t, y) := by
    funext y
    exact congrFun (smoothCKSpatialDirac_smoothAxialMul (n := n) ha1' hb1' hQ hE) (t, y)
  have hD2 : smoothDirac (fun y => smoothAxialMul n a' b' Q (t, y)) x =
      smoothAxialMul n (fun q => -(ν * b' q) - 2 * q.2 * axialRadialDeriv b' q)
        (fun q => 2 * axialRadialDeriv a' q) Q (t, x) :=
    congrFun (smoothCKSpatialDirac_smoothAxialMul (n := n) ha'c hb'c hQ hE) (t, x)
  rw [smoothCKLaplacian, smoothCKTimeDerivative_smoothAxialMul ha1 hb1,
    smoothCKTimeDerivative_smoothAxialMul hTa hTb, hDD, hD1, hD2]
  simp only [smoothAxialMul_apply, axialRadialLaplacian]
  rw [hRa', hRb']
  simp only [hb']
  module

/-- **`Δ_{n+1}ʲ (F Q) = (L_{n+2λ}ʲ a + x L_{n+2λ+2}ʲ b) Q`** for smooth coefficients. -/
theorem smoothCKLaplacian_iterate_smoothAxialMul {lam : ℝ} {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = lam • Q x) (j : ℕ) :
    smoothCKLaplacian^[j] (smoothAxialMul n a b Q) =
      smoothAxialMul n ((axialRadialLaplacian ((n : ℝ) + 2 * lam))^[j] a)
        ((axialRadialLaplacian ((n : ℝ) + 2 * lam + 2))^[j] b) Q := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply',
        smoothCKLaplacian_smoothAxialMul
          ((contDiff_axialRadialLaplacian_iterate ha _ j).of_le (by simp))
          ((contDiff_axialRadialLaplacian_iterate hb _ j).of_le (by simp)) hQ hE]

/-! ### The weighted Cauchy–Riemann system -/

/-- **`(∂₀ + D)(F Q) = (ν − n − 2λ) b Q`** for coefficients of weight `ν`: weight `n + 2k` is
Sommen's Vekua system for `(A + ωB) Pₖ` [Som00, p. 900], with `A = a(x₀, r²)`,
`B = r b(x₀, r²)`. -/
theorem smoothCKDirac_smoothAxialMul_of_axialCauchyRiemann {lam ν : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann ν a b) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    smoothCKDirac (smoothAxialMul n a b Q) =
      smoothAxialMul n (fun q => (ν - (n + 2 * lam)) * b q) (fun _ => 0) Q := by
  rw [smoothCKDirac_smoothAxialMul ha hb hQ hE]
  funext p
  simp only [smoothAxialMul_apply, h.1, h.2]
  congr 2 <;> ring

/-- **Weight `n + 2λ` is monogenicity of `F Q`.** -/
theorem smoothCKDirac_smoothAxialMul_eq_zero_of_axialCauchyRiemann {lam : ℝ} {a b : ℝ × ℝ → ℝ}
    (h : AxialCauchyRiemann ((n : ℝ) + 2 * lam) a b) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    smoothCKDirac (smoothAxialMul n a b Q) = 0 := by
  rw [smoothCKDirac_smoothAxialMul_of_axialCauchyRiemann h ha hb hQ hE]
  funext p
  simp [smoothAxialMul_apply]

/-- **`Δ_{n+1}ʲ (F Q) = ∏_{t<j} 2(n + 2λ − c − 2t) · (∂_sʲ a + x ∂_sʲ b) Q`** for a smooth pair of
weight `c`: Sce's recursion of `Axial/FueterSce.lean` at index `n + 2λ`. -/
theorem smoothCKLaplacian_iterate_smoothAxialMul_of_axialCauchyRiemann {lam c : ℝ}
    {a b : ℝ × ℝ → ℝ} (h : AxialCauchyRiemann c a b) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) (j : ℕ) :
    smoothCKLaplacian^[j] (smoothAxialMul n a b Q) =
      smoothAxialMul n
        (fun q => (∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam - c - 2 * t)) *
          axialRadialDeriv^[j] a q)
        (fun q => (∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam - c - 2 * t)) *
          axialRadialDeriv^[j] b q) Q := by
  rw [smoothCKLaplacian_iterate_smoothAxialMul ha hb hQ hE,
    axialRadialLaplacian_iterate_fst h ha hb, axialRadialLaplacian_iterate_snd h ha hb]
  have hprod : ∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam + 2 - c - 2 - 2 * t) =
      ∏ t ∈ Finset.range j, 2 * ((n : ℝ) + 2 * lam - c - 2 * t) :=
    Finset.prod_congr rfl fun t _ => by ring
  rw [hprod]

/-! ### Sommen's theorem -/

/-- `∏_{t<M} 2(2M − 2t) = 4ᴹ M!`, with `2M = n + 2k − 1`. -/
theorem prod_range_two_mul_sommen (m k : ℕ) :
    ∏ t ∈ Finset.range (k + m),
        2 * (((2 * m + 1 : ℕ) : ℝ) + 2 * (k : ℝ) - 1 - 2 * t) =
      4 ^ (k + m) * (k + m).factorial := by
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
    show (4 : ℝ) ^ (k + m) = ∏ _i ∈ Finset.range (k + m), (4 : ℝ) by simp,
    ← Finset.prod_mul_distrib, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **Sommen's function in closed form**: for `n = 2m + 1`, holomorphic `α + iβ` and `Q` smooth
monogenic with `E Q = k Q`,
`Δ_{n+1}^{k+m} [(a + x b) Q] = 4^{k+m} (k+m)! (∂_s^{k+m} a + x ∂_s^{k+m} b) Q`. -/
theorem smoothCKLaplacian_iterate_smoothAxialMul_odd (m k : ℕ) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {Q : EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) :
    smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b Q) =
      smoothAxialMul (2 * m + 1)
        (fun q => 4 ^ (k + m) * (k + m).factorial * axialRadialDeriv^[k + m] a q)
        (fun q => 4 ^ (k + m) * (k + m).factorial * axialRadialDeriv^[k + m] b q) Q := by
  rw [smoothCKLaplacian_iterate_smoothAxialMul_of_axialCauchyRiemann
    (axialCauchyRiemann_one h₀ h₁) ha hb hQ hE, prod_range_two_mul_sommen]

/-- **Sommen's theorem for smooth axial functions and a smooth right factor**: for odd
`n = 2m + 1`, smooth `a`, `b` satisfying the axial Cauchy–Riemann equations of
`axial_cauchyRiemann`, and `Q` smooth monogenic with `E Q = k Q`,
`Δ_{n+1}^{k+m} [(a(x₀, |x|²) + x b(x₀, |x|²)) Q(x)]` is monogenic on all of `ℝ^{n+1}`. -/
theorem smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul (m k : ℕ) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {Q : EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) :
    smoothCKDirac (smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b Q)) = 0 := by
  have h := axialCauchyRiemann_one h₀ h₁
  have hA := contDiff_axialRadialDeriv_iterate ha (k + m)
  have hB := contDiff_axialRadialDeriv_iterate hb (k + m)
  rw [smoothCKLaplacian_iterate_smoothAxialMul_odd m k ha hb h₀ h₁ hQ hE]
  set K : ℝ := 4 ^ (k + m) * (k + m).factorial
  have hw : AxialCauchyRiemann (((2 * m + 1 : ℕ) : ℝ) + 2 * (k : ℝ))
      (fun q => K * axialRadialDeriv^[k + m] a q) (fun q => K * axialRadialDeriv^[k + m] b q) := by
    have h' := (h.radialShift_iterate ha hb (k + m)).const_mul (hA.differentiable (by simp))
      (hB.differentiable (by simp)) K
    convert h' using 1
    push_cast
    ring
  exact smoothCKDirac_smoothAxialMul_eq_zero_of_axialCauchyRiemann hw
    (contDiff_const.mul (hA.of_le (by simp))) (contDiff_const.mul (hB.of_le (by simp))) hQ hE

/-! ### Homogeneous monogenic polynomials -/

/-- The realization of a homogeneous monogenic polynomial `Pₖ` is smooth monogenic with
`E Pₖ = k Pₖ` (Euler's identity, `smoothEuler_eq_smul_of_homogeneous`). -/
theorem smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousCliffordSubmodule n k) (x : EuclideanPoint n) :
    smoothEuler (cliffordPolynomialRealize n P) x =
      (k : ℝ) • cliffordPolynomialRealize n P x :=
  smoothEuler_eq_smul_of_homogeneous
    (fun t _ => by rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, Real.rpow_natCast])
    (((cliffordPolynomialRealize_smooth P).differentiable (by simp)) x)

/-- **Sommen's theorem for smooth axial functions** [Som00, Theorem 1, p. 900], for odd
`n = 2m + 1` and `Pₖ` a homogeneous monogenic polynomial of degree `k`: if `a`, `b` are smooth
and satisfy the axial Cauchy–Riemann equations of `axial_cauchyRiemann` —
`α + iβ = a(x₀, r²) + i r b(x₀, r²)` is holomorphic in `x₀ + ir` — then
`Δ_{n+1}^{k+m} [(a(x₀, |x|²) + x b(x₀, |x|²)) Pₖ(x)]`, off the axis
`Δ_{n+1}^{k+(n−1)/2} [(α + ωβ) Pₖ]`, is monogenic on all of `ℝ^{n+1}`.  At `k = 0`, `P₀ = 1`
it is `smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`. -/
theorem smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial (m : ℕ) {k : ℕ}
    {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) :
    smoothCKDirac (smoothCKLaplacian^[k + m]
      (smoothAxialMul (2 * m + 1) a b (cliffordPolynomialRealize (2 * m + 1) P))) = 0 :=
  smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul m k ha hb h₀ h₁
    (polynomialMonogenic_realize_smoothMonogenic hmono)
    (smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hP)

end CliffordAnalysis
