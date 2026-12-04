/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PolynomialFischer.Almansi
public import CliffordAnalysis.Smooth.ScalarHarmonic
public import CliffordAnalysis.Smooth.Inversion
public import CliffordAnalysis.Spherical.HomogeneousMonogenic
public import CliffordAnalysis.Spherical.Restriction

/-!
# The Kelvin transform and the outer spherical harmonics

Write `ρ = |x|² = ∑ xᵢ²` (`euclideanNormSq`), so that `|x|^a = ρ^(a/2)`, and `σ(x) = x / |x|²`
(`inversionMap`).  This file proves, for Clifford-valued functions on `ℝⁿ ∖ {0}` and so for each
real coordinate:

* **the radial-power lemma** (`smoothLaplacian_rpow_smul_of_homogeneous`): for `h` `C²` near
  `x ≠ 0` and positively homogeneous of real degree `k` there, and any real `a`,

  `Δ(|x|^a h) = |x|^a Δh + a (a + n − 2 + 2k) |x|^(a−2) h`.

  It is Euler's identity `E h = k h` (`Smooth/Euler.lean`) substituted into the general formula
  `Δ(ρ^b h) = ρ^b Δh + ρ^(b−1) (2b(2b + n − 2) h + 4b E h)` (`smoothLaplacian_rpow_smul_apply`),
  which needs no homogeneity.
* **the outer spherical harmonics** `|x|^{2−n−2k} h_k`, `h_k ∈ H_k` (`outerSphericalHarmonic`):
  harmonic off the origin (`smoothLaplacian_outerSphericalHarmonic`), homogeneous of degree
  `2 − n − k` (`outerSphericalHarmonic_smul`); and for `h_k ≠ 0`, `n ≥ 1`, the exponents `a` with
  `|x|^a h_k` harmonic off the origin are exactly `0` and `2 − n − 2k`
  (`smoothLaplacian_rpow_smul_eqOn_zero_iff`).  Their space `{|x|^{2−n−2k} h : h ∈ H_k}`
  (`outerSphericalHarmonicSubmodule`) has the dimension of `H_k` for `n ≥ 1`
  (`finrank_outerSphericalHarmonic`), `h ↦ |x|^{2−n−2k} h` being injective; for `n = 0` it is the
  zero map, `ℝ⁰ ∖ {0}` being empty.
* **the Kelvin transform** `K[u](x) = |x|^{2−n} u(x / |x|²)` (`kelvinTransform`): an involution off
  the origin (`kelvinTransform_kelvinTransform`), `K[u] = |x|^{2−n−2k} u` for `u` homogeneous of
  degree `k` (`kelvinTransform_of_homogeneous`), and **Kelvin's formula**

  `Δ(K u)(x) = |x|⁻⁴ K(Δu)(x)`   (`smoothLaplacian_kelvinTransform_apply`)

  for `u` `C²` near `x / |x|²`, which [DSS92, II.0.2.5, p. 155] states, for `m ≥ 2` in
  `ℝ^{m+1}`, as `Δₓu(x) = |x'|^{m+3} Δ_{x'}[|x'|^{1−m} u(x'/|x'|²)]`; here it holds for every `n`.
  Hence `K` preserves harmonicity: `C²` and harmonic on an open `Ω` gives harmonic on
  `{x ≠ 0 : x / |x|² ∈ Ω}` (`kelvinTransform_smoothLaplacian_eqOn_zero`, and against mathlib's
  `HarmonicOnNhd`, `kelvinTransform_harmonicOnNhd`).  The source derives from its formula that
  `u` is harmonic in a ball exactly when `K[u]` is harmonic outside the inverted ball and tends to
  `0` at infinity; the statement here is local.  For a harmonic polynomial
  `h = ∑ₖ hₖ`, `K[h] = ∑ₖ |x|^{2−n−2k} hₖ` is harmonic off the origin
  (`smoothLaplacian_kelvinTransform_realize`, `kelvinTransform_realize_eq_sum`), and `K` carries
  `H_k` onto the outer spherical harmonics of degree `k` (`mem_outerSphericalHarmonic_iff`).
  Conversely, for `n ≥ 2` every function harmonic on `ℝⁿ ∖ {0}` and homogeneous of degree
  `2 − n − k` is one, with Clifford-valued `h_k` (`Spherical/OuterHarmonic.lean`).
* **the monogenic inversion** of `Smooth/Inversion.lean` is `K` followed by left multiplication by
  `x / |x|²`: `I* f (x) = (x / |x|²) K[f](x)` (`smoothInversion_eq_ι_mul_kelvinTransform`).

**Low dimensions.**  For `n = 2`, `|x|^{2−n} = 1` and `K[u] = u ∘ σ` (`kelvinTransform_two`): the
classical conformal invariance of the planar Laplacian, and the outer exponent `2 − n − 2k = −2k`
meets the inner one `0` at `k = 0`.  For `n = 1`, `K[u](x) = |x| u(1/x)`, `H_k = 0` for `k ≥ 2`,
and the outer spherical harmonics are spanned by `|x|` and `x/|x|`; nothing above excludes it.

**Method.**  No second-order chain rule is used.  At a point, `∂ᵢ∂ᵢ` is a second derivative along
the coordinate line (`euclideanCliffordCoordinateEquiv_smoothPartial_smoothPartial`), on which
`ρ` is `C + t²`, and `Δ = ∑ᵢ ∂ᵢ∂ᵢ` holds for a function `C²` only near the point
(`smoothLaplacian_apply_eq_sum`).  For `u ∘ σ`, the first-order chain rule of
`Smooth/Inversion.lean` along each line, a pointwise product rule
(`smoothPartial_sum_smul_mul_apply`) and three identities for the Jacobian
`Jᵢⱼ = δᵢⱼ/ρ − 2xᵢxⱼ/ρ²` — conformality `∑ᵢ JᵢⱼJᵢₗ = δⱼₗ/ρ²`, divergence
`∑ᵢ ∂ᵢJᵢⱼ = (4 − 2n) xⱼ/ρ²` and `∑ᵢ xᵢJᵢⱼ = −xⱼ/ρ` — give
`Δ(u ∘ σ) = ρ⁻² (Δu) ∘ σ + ((4 − 2n)/ρ) (E u) ∘ σ` (`smoothLaplacian_comp_inversionMap_apply`)
and `E(u ∘ σ) = −(E u) ∘ σ`; the radial factor `ρ^((2−n)/2)` cancels the Euler term exactly.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff
open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## Coordinate derivatives along coordinate lines -/

/-- The `s`-th coordinate of `∂ᵢ f (x)` is the derivative of the `s`-th coordinate of `f` along
the coordinate line through `x` in direction `i`; true by unfolding. -/
theorem euclideanCliffordCoordinateEquiv_smoothPartial (i : Fin n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n)
    (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (smoothPartial i f x) s =
      deriv (fun t : ℝ => euclideanCliffordCoordinateEquiv n (f (Function.update x i t)) s)
        (x i) := by
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]

/-- The `s`-th coordinate of `∂ᵢ∂ᵢ f (x)` is the second derivative of the `s`-th coordinate of `f`
along the coordinate line through `x` in direction `i`: the inner derivative, taken at a point
of that line, differentiates along the same line. -/
theorem euclideanCliffordCoordinateEquiv_smoothPartial_smoothPartial (i : Fin n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n)
    (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (smoothPartial i (smoothPartial i f) x) s =
      deriv (deriv fun t : ℝ =>
        euclideanCliffordCoordinateEquiv n (f (Function.update x i t)) s) (x i) := by
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, Function.update_idem,
    Function.update_self]

/-- Along the coordinate line through a point where `f` is differentiable, each coordinate of `f`
has the corresponding coordinate of `∂ᵢ f` as its derivative. -/
theorem hasDerivAt_coord_update {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (i : Fin n)
    (s : Finset (Fin n)) :
    HasDerivAt (fun t : ℝ => euclideanCliffordCoordinateEquiv n (f (Function.update x i t)) s)
      (euclideanCliffordCoordinateEquiv n (smoothPartial i f x) s) (x i) := by
  have hg : HasFDerivAt (cliffordCoordinates f) (fderiv ℝ (cliffordCoordinates f) x)
      (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
    s).hasFDerivAt.comp_hasDerivAt (x i) (hg.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))))
  have hval := congrFun (cliffordCoordinates_smoothPartial_apply i f x hf) s
  simp only [cliffordCoordinates_apply] at hval
  rw [hval]
  exact hcomp

/-- **The Laplacian is the sum of the second coordinate derivatives at a point**, for a function
`C²` near that point only.  The global `smoothLaplacian_eq_sum_of_cliffordContDiff`, applied to a
local extension and transported back by locality. -/
theorem smoothLaplacian_apply_eq_sum {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : ContDiffAt ℝ 2 (cliffordCoordinates f) x) :
    smoothLaplacian f x = ∑ i, smoothPartial i (smoothPartial i f) x := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVu, hVo, hxV⟩ := mem_nhds_iff.1 hu
  obtain ⟨g, hg, hfg⟩ := CliffordContDiffOn.exists_cliffordContDiff_eventuallyEq (k := 2)
    (f := f) (Ω := V) (hfu.mono hVu) hVo hxV
  have hpart : ∀ i, smoothPartial i f =ᶠ[𝓝 x] smoothPartial i g := fun i => by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothPartial_congr_of_eventuallyEq i hy
  rw [smoothLaplacian_congr_of_eventuallyEq hfg, smoothLaplacian_eq_sum_of_cliffordContDiff hg]
  exact Finset.sum_congr rfl fun i _ => (smoothPartial_congr_of_eventuallyEq i (hpart i)).symm

/-! ## Two one-variable computations -/

/-- The second derivative of a product, at a point where both factors are `C²`. -/
theorem deriv_deriv_mul_of_contDiffAt {p c : ℝ → ℝ} {t₀ : ℝ} (hp : ContDiffAt ℝ 2 p t₀)
    (hc : ContDiffAt ℝ 2 c t₀) :
    deriv (deriv fun t => p t * c t) t₀ =
      deriv (deriv p) t₀ * c t₀ + 2 * (deriv p t₀ * deriv c t₀) +
        p t₀ * deriv (deriv c) t₀ := by
  have hd : ∀ {q : ℝ → ℝ}, ContDiffAt ℝ 2 q t₀ →
      (∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ q t) ∧ DifferentiableAt ℝ (deriv q) t₀ := by
    intro q hq
    refine ⟨(hq.eventually (by simp)).mono fun t ht => ht.differentiableAt (by norm_num), ?_⟩
    have h1 : ContDiffAt ℝ 1 (fun t => fderiv ℝ q t 1) t₀ :=
      (hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.differentiableAt (by norm_num)
  obtain ⟨hp1, hp2⟩ := hd hp
  obtain ⟨hc1, hc2⟩ := hd hc
  have heq : deriv (fun t => p t * c t) =ᶠ[𝓝 t₀]
      fun t => deriv p t * c t + p t * deriv c t := by
    filter_upwards [hp1, hc1] with t hpt hct
    exact deriv_mul hpt hct
  have h3 : HasDerivAt (fun t => deriv p t * c t + p t * deriv c t)
      (deriv (deriv p) t₀ * c t₀ + deriv p t₀ * deriv c t₀ +
        (deriv p t₀ * deriv c t₀ + p t₀ * deriv (deriv c) t₀)) t₀ :=
    (hp2.hasDerivAt.mul hc1.self_of_nhds.hasDerivAt).add
      (hp1.self_of_nhds.hasDerivAt.mul hc2.hasDerivAt)
  rw [heq.deriv_eq, h3.deriv]
  ring

/-- `t ↦ (C + t²)^b` has derivative `2 t b (C + t²)^(b − 1)` where `C + t² ≠ 0`. -/
theorem hasDerivAt_rpow_quadratic {C b t : ℝ} (h : C + t ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ => (C + t ^ 2) ^ b) (2 * t * b * (C + t ^ 2) ^ (b - 1)) t := by
  have hq : HasDerivAt (fun t : ℝ => C + t ^ 2) (2 * t) t :=
    ((hasDerivAt_pow 2 t).const_add C).congr_deriv (by norm_num)
  exact hq.rpow_const (Or.inl h)

/-- The second derivative of `t ↦ (C + t²)^b` where `C + t² > 0`. -/
theorem deriv_deriv_rpow_quadratic {C b t₀ : ℝ} (h : 0 < C + t₀ ^ 2) :
    deriv (deriv fun t : ℝ => (C + t ^ 2) ^ b) t₀ =
      2 * b * (C + t₀ ^ 2) ^ (b - 1) +
        4 * b * (b - 1) * t₀ ^ 2 * (C + t₀ ^ 2) ^ (b - 2) := by
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < C + t ^ 2 :=
    (continuousAt_const.add (continuousAt_id.pow 2)).eventually (Ioi_mem_nhds h)
  have heq : deriv (fun t : ℝ => (C + t ^ 2) ^ b) =ᶠ[𝓝 t₀]
      fun t => 2 * t * b * (C + t ^ 2) ^ (b - 1) := by
    filter_upwards [hev] with t ht
    exact (hasDerivAt_rpow_quadratic ht.ne').deriv
  have h2 : HasDerivAt (fun t => 2 * t * b * (C + t ^ 2) ^ (b - 1))
      (2 * 1 * b * (C + t₀ ^ 2) ^ (b - 1) +
        2 * t₀ * b * (2 * t₀ * (b - 1) * (C + t₀ ^ 2) ^ (b - 1 - 1))) t₀ :=
    (((hasDerivAt_id t₀).const_mul 2).mul_const b).mul
      (hasDerivAt_rpow_quadratic (b := b - 1) h.ne')
  rw [heq.deriv_eq, h2.deriv, show b - 1 - 1 = b - 2 by ring]
  ring

/-- `|x + (t − xᵢ) eᵢ|² = |x|² − xᵢ² + t²`. -/
theorem euclideanNormSq_update (x : EuclideanPoint n) (i : Fin n) (t : ℝ) :
    euclideanNormSq (Function.update x i t) = euclideanNormSq x - x i ^ 2 + t ^ 2 := by
  have h : ∀ y : EuclideanPoint n,
      euclideanNormSq y = y i ^ 2 + ∑ j ∈ Finset.univ.erase i, y j ^ 2 := fun y =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [h, h x, Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, Function.update x i t j ^ 2 =
      ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  ring

/-! ## The radial-power lemma -/

/-- **The Laplacian of `|x|^{2b} h`**, with `ρ = |x|²`: at `x ≠ 0`, for `h` merely `C²` near `x`,

`Δ(ρ^b h) = ρ^b Δh + ρ^(b−1) (2b(2b + n − 2) h + 4b E h)`,

`E` the Euler operator.  Along the coordinate line through `x` in direction `i`, `ρ` is
`C + t²`, so each `∂ᵢ∂ᵢ` is a one-variable product rule; summing, the three terms are `ρ^b Δh`,
`4b ρ^(b−1) ∑ xᵢ ∂ᵢ h` and `(2bn + 4b(b − 1)) ρ^(b−1) h`. -/
theorem smoothLaplacian_rpow_smul_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hh : ContDiffAt ℝ 2 (cliffordCoordinates h) x)
    (b : ℝ) :
    smoothLaplacian (fun y => euclideanNormSq y ^ b • h y) x =
      euclideanNormSq x ^ b • smoothLaplacian h x +
        euclideanNormSq x ^ (b - 1) •
          ((2 * b * (2 * b + n - 2)) • h x + (4 * b) • smoothEuler h x) := by
  set ρ := euclideanNormSq x with hρdef
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  have hρpos : 0 < ρ := lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm hρ)
  have hφ : ContDiffAt ℝ 2 (fun y => euclideanNormSq y ^ b) x :=
    ((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).contDiffAt.of_le (by simp)).rpow_const_of_ne hρ
  have hcoord : cliffordCoordinates (fun y => euclideanNormSq y ^ b • h y) =
      fun y => euclideanNormSq y ^ b • cliffordCoordinates h y := by
    funext y
    simp [cliffordCoordinates_apply, map_smul]
  have hg : ContDiffAt ℝ 2 (cliffordCoordinates (fun y => euclideanNormSq y ^ b • h y)) x := by
    rw [hcoord]
    exact hφ.smul hh
  have hdir : ∀ (i : Fin n) (s : Finset (Fin n)), euclideanCliffordCoordinateEquiv n
      (smoothPartial i (smoothPartial i (fun y => euclideanNormSq y ^ b • h y)) x) s =
      (2 * b * ρ ^ (b - 1) + 4 * b * (b - 1) * x i ^ 2 * ρ ^ (b - 2)) *
          euclideanCliffordCoordinateEquiv n (h x) s +
        2 * ((2 * x i * b * ρ ^ (b - 1)) *
          euclideanCliffordCoordinateEquiv n (smoothPartial i h x) s) +
        ρ ^ b * euclideanCliffordCoordinateEquiv n (smoothPartial i (smoothPartial i h) x) s := by
    intro i s
    set C := ρ - x i ^ 2 with hCdef
    have hCρ : C + x i ^ 2 = ρ := by rw [hCdef]; ring
    have hline : (fun t : ℝ => euclideanCliffordCoordinateEquiv n
        (euclideanNormSq (Function.update x i t) ^ b • h (Function.update x i t)) s) =
        fun t => (C + t ^ 2) ^ b *
          euclideanCliffordCoordinateEquiv n (h (Function.update x i t)) s := by
      funext t
      rw [map_smul, Pi.smul_apply, smul_eq_mul, euclideanNormSq_update]
    have hC : 0 < C + x i ^ 2 := by rw [hCρ]; exact hρpos
    have hp : ContDiffAt ℝ 2 (fun t : ℝ => (C + t ^ 2) ^ b) (x i) :=
      (contDiffAt_const.add (contDiffAt_id.pow 2)).rpow_const_of_ne hC.ne'
    have hh' : ContDiffAt ℝ 2 (cliffordCoordinates h) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact hh
    have hc : ContDiffAt ℝ 2 (fun t : ℝ =>
        euclideanCliffordCoordinateEquiv n (h (Function.update x i t)) s) (x i) :=
      (contDiff_apply ℝ (fun _ => ℝ) s).contDiffAt.comp (x i)
        (hh'.comp (x i) (contDiff_update 2 x i).contDiffAt)
    rw [euclideanCliffordCoordinateEquiv_smoothPartial_smoothPartial,
      euclideanCliffordCoordinateEquiv_smoothPartial_smoothPartial,
      euclideanCliffordCoordinateEquiv_smoothPartial, hline, deriv_deriv_mul_of_contDiffAt hp hc,
      deriv_deriv_rpow_quadratic hC, (hasDerivAt_rpow_quadratic hC.ne').deriv, hCρ,
      Function.update_eq_self]
  rw [smoothLaplacian_apply_eq_sum hg, smoothLaplacian_apply_eq_sum hh]
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  have hS : ρ ^ (b - 2) = ρ ^ (b - 1) / ρ := by
    rw [show b - 2 = b - 1 - 1 by ring, Real.rpow_sub_one hρ]
  have hsq : ∑ i, x i ^ 2 = ρ := rfl
  simp only [smoothEuler, map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, hdir]
  have hterm : ∀ i, (2 * b * ρ ^ (b - 1) + 4 * b * (b - 1) * x i ^ 2 * ρ ^ (b - 2)) *
          euclideanCliffordCoordinateEquiv n (h x) s +
        2 * ((2 * x i * b * ρ ^ (b - 1)) *
          euclideanCliffordCoordinateEquiv n (smoothPartial i h x) s) +
        ρ ^ b * euclideanCliffordCoordinateEquiv n (smoothPartial i (smoothPartial i h) x) s =
      2 * b * ρ ^ (b - 1) * euclideanCliffordCoordinateEquiv n (h x) s +
        4 * b * (b - 1) * ρ ^ (b - 2) * euclideanCliffordCoordinateEquiv n (h x) s * x i ^ 2 +
        4 * b * ρ ^ (b - 1) * (x i * euclideanCliffordCoordinateEquiv n (smoothPartial i h x) s) +
        ρ ^ b * euclideanCliffordCoordinateEquiv n (smoothPartial i (smoothPartial i h) x) s :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hsq, hS]
  field_simp
  ring

/-- **The radial-power lemma**: for `h` `C²` near `x ≠ 0` and positively homogeneous of real
degree `k` near `x`, and any real `a`,

`Δ(|x|^a h) = |x|^a Δh + a (a + n − 2 + 2k) |x|^(a−2) h`,

with `|x|^a = ρ^(a/2)`, `ρ = |x|²`.  Euler's identity `E h = k h`
(`smoothEuler_eq_smul_of_eventually_homogeneous`) turns the Euler term of
`smoothLaplacian_rpow_smul_apply` into a multiple of `h`. -/
theorem smoothLaplacian_rpow_smul_of_homogeneous
    {h : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n} {k : ℝ}
    (hx : x ≠ 0) (hh : ContDiffAt ℝ 2 (cliffordCoordinates h) x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), h (t • x) = t ^ k • h x) (a : ℝ) :
    smoothLaplacian (fun y => euclideanNormSq y ^ (a / 2) • h y) x =
      euclideanNormSq x ^ (a / 2) • smoothLaplacian h x +
        (a * (a + n - 2 + 2 * k) * euclideanNormSq x ^ (a / 2 - 1)) • h x := by
  rw [smoothLaplacian_rpow_smul_apply hx hh,
    smoothEuler_eq_smul_of_eventually_homogeneous hhom (hh.differentiableAt (by norm_num)),
    smul_smul, ← add_smul, smul_smul]
  congr 2
  ring

/-! ## Outer spherical harmonics -/

/-- The realization of a homogeneous scalar polynomial of degree `k` is homogeneous of real
degree `k`. -/
theorem realize_ofMvPolynomial_smul_of_isHomogeneous {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (t : ℝ) (y : EuclideanPoint n) :
    cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p) (t • y) =
      t ^ (k : ℝ) • cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p) y := by
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
    (CliffordPolynomial.ofMvPolynomial_mem_homogeneous hp), Real.rpow_natCast]

/-- The realization of a Clifford polynomial is `C²`. -/
theorem contDiffAt_two_cliffordPolynomialRealize (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    ContDiffAt ℝ 2 (cliffordCoordinates (cliffordPolynomialRealize n P)) x :=
  ContDiff.contDiffAt ((cliffordPolynomialRealize_smooth P).cliffordContDiff 2)

/-- The **outer spherical harmonic** `|x|^{2−n−2k} h` attached to a scalar polynomial `h`, read
in degree `k`: `ρ^((2 − n − 2k)/2) h(x)` with `ρ = |x|²`.  For `h` homogeneous harmonic of degree
`k` it is harmonic off the origin (`smoothLaplacian_outerSphericalHarmonic`) and positively
homogeneous of degree `2 − n − k` (`outerSphericalHarmonic_smul`). -/
def outerSphericalHarmonic (n k : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => euclideanNormSq y ^ ((2 - (n : ℝ) - 2 * k) / 2) •
    cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p) y

/-- **`|x|^{2−n−2k} h_k` is harmonic on `ℝⁿ ∖ {0}`** for every homogeneous harmonic polynomial
`h_k` of degree `k`: the radial-power lemma with `a = 2 − n − 2k`, where `a + n − 2 + 2k = 0`. -/
theorem smoothLaplacian_outerSphericalHarmonic {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothLaplacian (outerSphericalHarmonic n k p) x = 0 := by
  rw [mem_scalarHarmonicSubmodule] at hp
  unfold outerSphericalHarmonic
  rw [smoothLaplacian_rpow_smul_of_homogeneous hx
    (contDiffAt_two_cliffordPolynomialRealize _ x)
    (eventually_homogeneous_of_forall fun t _ =>
      realize_ofMvPolynomial_smul_of_isHomogeneous hp.1 t x),
    ScalarHarmonic.smoothLaplacian_realize_eq_zero hp.2]
  have hc : (2 - (n : ℝ) - 2 * k) + n - 2 + 2 * k = 0 := by ring
  simp [hc]

/-- **Which radial powers keep a harmonic polynomial harmonic.**  For `n ≥ 1` and a nonzero
homogeneous harmonic polynomial `h` of degree `k`, `|x|^a h` is harmonic on `ℝⁿ ∖ {0}` exactly for
`a = 0` and `a = 2 − n − 2k`: the coefficient `a (a + n − 2 + 2k)` of the radial-power lemma
must vanish, `h` being nonzero somewhere off the origin.  For `n = 2`, `k = 0` the two exponents
coincide. -/
theorem smoothLaplacian_rpow_smul_eqOn_zero_iff (hn : 1 ≤ n) {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) (hp0 : p ≠ 0) (a : ℝ) :
    Set.EqOn (smoothLaplacian fun y => euclideanNormSq y ^ (a / 2) •
        cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p) y) 0 {0}ᶜ ↔
      a = 0 ∨ a = 2 - n - 2 * k := by
  rw [mem_scalarHarmonicSubmodule] at hp
  have hformula : ∀ x : EuclideanPoint n, x ≠ 0 →
      smoothLaplacian (fun y => euclideanNormSq y ^ (a / 2) •
        cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p) y) x =
      (a * (a + n - 2 + 2 * k) * euclideanNormSq x ^ (a / 2 - 1)) •
        cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p) x := fun x hx => by
    rw [smoothLaplacian_rpow_smul_of_homogeneous hx (contDiffAt_two_cliffordPolynomialRealize _ x)
      (eventually_homogeneous_of_forall fun t _ =>
        realize_ofMvPolynomial_smul_of_isHomogeneous hp.1 t x),
      ScalarHarmonic.smoothLaplacian_realize_eq_zero hp.2]
    simp
  have hcoef : a * (a + n - 2 + 2 * k) = 0 ↔ a = 0 ∨ a = 2 - n - 2 * k := by
    rw [mul_eq_zero]
    exact or_congr Iff.rfl ⟨fun h => by linarith, fun h => by linarith⟩
  rw [← hcoef]
  constructor
  · intro hΔ
    by_contra hc
    apply hp0
    apply ofMvPolynomial_injective n
    rw [show CliffordPolynomial.ofMvPolynomial (0 : MvPolynomial (Fin n) ℝ) = 0 from
      map_zero (ofMvPolynomialLinearMap n)]
    refine cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero hn fun x hx => ?_
    have hx0 : x ≠ 0 := hx
    have h1 := hΔ hx
    rw [hformula x hx0, Pi.zero_apply] at h1
    have hρ : 0 < euclideanNormSq x :=
      lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx0))
    exact (smul_eq_zero.1 h1).resolve_left
      (mul_ne_zero hc (Real.rpow_pos_of_pos hρ _).ne')
  · intro hc x hx
    rw [hformula x hx, hc, zero_mul, zero_smul, Pi.zero_apply]

/-- **Outer spherical harmonics are homogeneous of degree `2 − n − k`.** -/
theorem outerSphericalHarmonic_smul {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) {t : ℝ} (ht : 0 < t) (y : EuclideanPoint n) :
    outerSphericalHarmonic n k p (t • y) =
      t ^ (2 - (n : ℝ) - k) • outerSphericalHarmonic n k p y := by
  simp only [outerSphericalHarmonic]
  rw [realize_ofMvPolynomial_smul_of_isHomogeneous hp, euclideanNormSq_smul,
    Real.mul_rpow (by positivity) (euclideanNormSq_nonneg y), smul_smul, smul_smul]
  congr 1
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, mul_right_comm, ← Real.rpow_add ht]
  congr 2
  push_cast
  ring

/-- The outer spherical harmonic of degree `k`, as a real-linear map on the homogeneous harmonic
polynomials `H_k`. -/
def outerSphericalHarmonicLinear (n k : ℕ) :
    scalarHarmonicSubmodule n k →ₗ[ℝ] (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  toFun p := outerSphericalHarmonic n k p
  map_add' p q := funext fun y => by
    simp [outerSphericalHarmonic, CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul,
      TensorProduct.tmul_add, smul_add]
  map_smul' r p := funext fun y => by
    simp [outerSphericalHarmonic, CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul,
      TensorProduct.tmul_smul, smul_comm r]

/-- **`h ↦ |x|^{2−n−2k} h` is injective on `H_k`** for `n ≥ 1`: the radial factor does not vanish
off the origin, and a polynomial vanishing there is zero. -/
theorem outerSphericalHarmonicLinear_injective (hn : 1 ≤ n) (k : ℕ) :
    Function.Injective (outerSphericalHarmonicLinear n k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hfun : outerSphericalHarmonic n k p = 0 := hp
  apply Subtype.ext
  apply ofMvPolynomial_injective n
  rw [Submodule.coe_zero, show CliffordPolynomial.ofMvPolynomial (0 : MvPolynomial (Fin n) ℝ) = 0
    from map_zero (ofMvPolynomialLinearMap n)]
  refine cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero hn fun x hx => ?_
  have hx0 : x ≠ 0 := hx
  have h1 := congrFun hfun x
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx0))
  exact (smul_eq_zero.1 h1).resolve_left (Real.rpow_pos_of_pos hρ _).ne'

/-- The **outer spherical harmonics of degree `k`**: the space `{|x|^{2−n−2k} h : h ∈ H_k}`. -/
def outerSphericalHarmonicSubmodule (n k : ℕ) :
    Submodule ℝ (EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  LinearMap.range (outerSphericalHarmonicLinear n k)

/-- **`dim {|x|^{2−n−2k} h : h ∈ H_k} = dim H_k`** for `n ≥ 1`. -/
theorem finrank_outerSphericalHarmonic (hn : 1 ≤ n) (k : ℕ) :
    Module.finrank ℝ (outerSphericalHarmonicSubmodule n k) =
      Module.finrank ℝ (scalarHarmonicSubmodule n k) :=
  (LinearEquiv.ofInjective _ (outerSphericalHarmonicLinear_injective hn k)).finrank_eq.symm

/-- Every outer spherical harmonic of degree `k` is harmonic on `ℝⁿ ∖ {0}`. -/
theorem smoothLaplacian_eq_zero_of_mem_outerSphericalHarmonic {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : F ∈ outerSphericalHarmonicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothLaplacian F x = 0 := by
  obtain ⟨p, rfl⟩ := hF
  exact smoothLaplacian_outerSphericalHarmonic p.2 hx

/-! ## The Jacobian of the inversion -/

/-- Contracting with a coordinate vector picks out a component. -/
theorem sum_standardBasisVector_mul (g : Fin n → ℝ) (j : Fin n) :
    ∑ i, standardBasisVector i j * g i = g j := by
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [standardBasisVector, Ne.symm hij])
    (by simp)]
  simp [standardBasisVector]

/-- `∑ᵢ xᵢ Jᵢⱼ = −xⱼ / ρ`: the inversion reverses the radial direction. -/
theorem sum_mul_inversionJacobian {x : EuclideanPoint n} (hx : x ≠ 0) (j : Fin n) :
    ∑ i, x i * inversionJacobian x i j = -(x j / euclideanNormSq x) := by
  set ρ := euclideanNormSq x
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  calc ∑ i, x i * inversionJacobian x i j
      = ∑ i, (standardBasisVector i j * (x i * ρ⁻¹) + (-(2 * x j) / ρ ^ 2) * x i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by rw [inversionJacobian]; ring
    _ = x j * ρ⁻¹ + (-(2 * x j) / ρ ^ 2) * ρ := by
        rw [Finset.sum_add_distrib, sum_standardBasisVector_mul (fun i => x i * ρ⁻¹),
          ← Finset.mul_sum]
        rfl
    _ = -(x j / ρ) := by field_simp; ring

/-- **The inversion is conformal**: `∑ᵢ Jᵢⱼ Jᵢₗ = δⱼₗ / ρ²`. -/
theorem sum_inversionJacobian_mul_inversionJacobian {x : EuclideanPoint n} (hx : x ≠ 0)
    (j l : Fin n) :
    ∑ i, inversionJacobian x i j * inversionJacobian x i l =
      standardBasisVector j l / euclideanNormSq x ^ 2 := by
  set ρ := euclideanNormSq x
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  set d : ℝ := -2 / ρ ^ 2
  calc ∑ i, inversionJacobian x i j * inversionJacobian x i l
      = ∑ i, (standardBasisVector i j * (standardBasisVector i l * ρ⁻¹ ^ 2 +
            ρ⁻¹ * d * x i * x l) + standardBasisVector i l * (ρ⁻¹ * d * x i * x j) +
            (d ^ 2 * x j * x l) * x i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by simp only [inversionJacobian, d]; ring
    _ = standardBasisVector j l * ρ⁻¹ ^ 2 + ρ⁻¹ * d * x j * x l + ρ⁻¹ * d * x l * x j +
          d ^ 2 * x j * x l * ρ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_standardBasisVector_mul (fun i => standardBasisVector i l * ρ⁻¹ ^ 2 +
            ρ⁻¹ * d * x i * x l),
          sum_standardBasisVector_mul (fun i => ρ⁻¹ * d * x i * x j), ← Finset.mul_sum]
        rfl
    _ = standardBasisVector j l / ρ ^ 2 := by simp only [d]; field_simp; ring

/-- The derivative of the Jacobian entry `Jᵢⱼ` along the `i`-th coordinate line. -/
theorem hasDerivAt_inversionJacobian_update {x : EuclideanPoint n} (hx : x ≠ 0) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => inversionJacobian (Function.update x i t) i j)
      (2 * (standardBasisVector i j * (-(2 * x i) / euclideanNormSq x ^ 2)) +
        x j * (-2 / euclideanNormSq x ^ 2 + 8 * x i ^ 2 / euclideanNormSq x ^ 3)) (x i) := by
  have hρ : euclideanNormSq (Function.update x i (x i)) ≠ 0 := by
    rw [Function.update_eq_self]; exact euclideanNormSq_ne_zero hx
  have h1 := hasDerivAt_euclideanNormSq_update x i
  have hA := (h1.inv hρ).const_mul (standardBasisVector i j)
  have hB := (hasDerivAt_update_apply x i j).mul
    ((((hasDerivAt_update_apply x i i).const_mul 2).neg).div (h1.pow 2) (pow_ne_zero 2 hρ))
  convert hA.add hB using 1
  · rfl
  have hρ' := euclideanNormSq_ne_zero hx
  simp only [Pi.div_apply, Pi.neg_apply, Pi.pow_apply, Function.update_self,
    Function.update_eq_self, standardBasisVector, Pi.single_eq_same]
  field_simp
  ring

/-- `∑ᵢ ∂ᵢ Jᵢⱼ = (4 − 2n) xⱼ / ρ²`: the divergence of the columns of the Jacobian. -/
theorem sum_deriv_inversionJacobian {x : EuclideanPoint n} (hx : x ≠ 0) (j : Fin n) :
    ∑ i, (2 * (standardBasisVector i j * (-(2 * x i) / euclideanNormSq x ^ 2)) +
        x j * (-2 / euclideanNormSq x ^ 2 + 8 * x i ^ 2 / euclideanNormSq x ^ 3)) =
      (4 - 2 * n) * x j / euclideanNormSq x ^ 2 := by
  set ρ := euclideanNormSq x
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  calc ∑ i, (2 * (standardBasisVector i j * (-(2 * x i) / ρ ^ 2)) +
        x j * (-2 / ρ ^ 2 + 8 * x i ^ 2 / ρ ^ 3))
      = ∑ i, (standardBasisVector i j * (-(4 * x i) / ρ ^ 2) + x j * (-2 / ρ ^ 2) +
          (8 * x j / ρ ^ 3) * x i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = -(4 * x j) / ρ ^ 2 + n * (x j * (-2 / ρ ^ 2)) + (8 * x j / ρ ^ 3) * ρ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_standardBasisVector_mul (fun i => -(4 * x i) / ρ ^ 2),
          ← Finset.mul_sum Finset.univ (fun i => x i ^ 2) (8 * x j / ρ ^ 3),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
    _ = (4 - 2 * n) * x j / ρ ^ 2 := by field_simp; ring

/-! ## A pointwise product rule -/

/-- **`∂ᵢ (∑ⱼ φⱼ Gⱼ) = ∑ⱼ (∂ᵢφⱼ Gⱼ + φⱼ ∂ᵢGⱼ)` at a point**, for real `φⱼ` differentiable along the
`i`-th coordinate line and Clifford-valued `Gⱼ` differentiable at the point. -/
theorem smoothPartial_sum_smul_mul_apply {ι : Type*} [Fintype ι] (i : Fin n)
    (x : EuclideanPoint n) (φ : ι → EuclideanPoint n → ℝ) (φ' : ι → ℝ)
    (G : ι → EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hφ : ∀ j, HasDerivAt (fun t : ℝ => φ j (Function.update x i t)) (φ' j) (x i))
    (hG : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (G j)) x) :
    smoothPartial i (fun y => ∑ j, φ j y • G j y) x =
      ∑ j, (φ' j • G j x + φ j x • smoothPartial i (G j) x) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  rw [euclideanCliffordCoordinateEquiv_smoothPartial]
  simp only [map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  refine (HasDerivAt.fun_sum fun j _ => ?_).deriv
  have h := (hφ j).mul (hasDerivAt_coord_update (hG j) i s)
  rwa [Function.update_eq_self] at h

/-! ## The Laplacian under the inversion -/

section Inversion

variable {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}

/-- `∂ᵢ (u ∘ σ) = ∑ⱼ Jᵢⱼ (∂ⱼ u) ∘ σ` off the origin, for `σ(x) = x / |x|²` and `u` `C¹`. -/
theorem smoothPartial_comp_inversionMap_apply (hu : CliffordContDiff 1 u) {y : EuclideanPoint n}
    (hy : y ≠ 0) (i : Fin n) :
    smoothPartial i (fun z => u (inversionMap z)) y =
      ∑ j, inversionJacobian y i j • smoothPartial j u (inversionMap y) :=
  smoothPartial_comp_apply i (differentiableAt_inversionMap hy)
    (hu.differentiable_cliffordCoordinates _) (hasDerivAt_inversionMap_update hy i)

/-- **The Euler operator under the inversion**: `E(u ∘ σ)(x) = −(E u)(σ x)` off the origin; `σ`
is homogeneous of degree `−1`. -/
theorem smoothEuler_comp_inversionMap_apply (hu : CliffordContDiff 1 u) (hx : x ≠ 0) :
    smoothEuler (fun z => u (inversionMap z)) x = -smoothEuler u (inversionMap x) := by
  simp only [smoothEuler, smoothPartial_comp_inversionMap_apply hu hx, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, sum_mul_inversionJacobian hx, inversionMap, neg_smul]
  congr 2

/-- **The Laplacian under the inversion**: off the origin, for `u` `C²`,

`Δ(u ∘ σ)(x) = ρ⁻² (Δu)(σ x) + ((4 − 2n)/ρ) (E u)(σ x)`,  `ρ = |x|²`.

The chain rule along each coordinate line, the conformality `∑ᵢ JᵢⱼJᵢₗ = δⱼₗ/ρ²` and the
divergence `∑ᵢ ∂ᵢJᵢⱼ = (4 − 2n) xⱼ/ρ²` of the Jacobian. -/
theorem smoothLaplacian_comp_inversionMap_apply (hu : CliffordContDiff 2 u) (hx : x ≠ 0) :
    smoothLaplacian (fun z => u (inversionMap z)) x =
      (euclideanNormSq x ^ 2)⁻¹ • smoothLaplacian u (inversionMap x) +
        ((4 - 2 * n) / euclideanNormSq x) • smoothEuler u (inversionMap x) := by
  set ρ := euclideanNormSq x with hρdef
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hx
  have hu1 : CliffordContDiff 1 u := hu.of_le (by norm_num)
  have hC2 : ContDiffAt ℝ 2 (cliffordCoordinates fun z => u (inversionMap z)) x :=
    ContDiffAt.comp (g := cliffordCoordinates u) x (ContDiff.contDiffAt hu)
      ((contDiffAt_inversionMap hx).of_le (by simp))
  have hpart : ∀ j, CliffordContDiff 1 (smoothPartial j u) := fun j => hu.smoothPartial j
  have hdir : ∀ i, smoothPartial i (smoothPartial i fun z => u (inversionMap z)) x =
      ∑ j, (((2 * (standardBasisVector i j * (-(2 * x i) / ρ ^ 2)) +
          x j * (-2 / ρ ^ 2 + 8 * x i ^ 2 / ρ ^ 3))) • smoothPartial j u (inversionMap x) +
        inversionJacobian x i j •
          ∑ l, inversionJacobian x i l • smoothPartial l (smoothPartial j u) (inversionMap x)) := by
    intro i
    have hev : smoothPartial i (fun z => u (inversionMap z)) =ᶠ[𝓝 x]
        fun y => ∑ j, inversionJacobian y i j • smoothPartial j u (inversionMap y) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact smoothPartial_comp_inversionMap_apply hu1 hy i
    rw [smoothPartial_congr_of_eventuallyEq i hev,
      smoothPartial_sum_smul_mul_apply i x (fun j y => inversionJacobian y i j) _
        (fun j y => smoothPartial j u (inversionMap y))
        (fun j => hasDerivAt_inversionJacobian_update hx i j)
        (fun j => ((hpart j).differentiable_cliffordCoordinates _).comp x
          (differentiableAt_inversionMap hx))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smoothPartial_comp_inversionMap_apply (hpart j) hx i]
  rw [smoothLaplacian_apply_eq_sum hC2, smoothLaplacian_eq_sum_of_cliffordContDiff hu]
  simp only [hdir, smoothEuler, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_inversionJacobian_mul_inversionJacobian hx]
    rw [Finset.sum_eq_single j]
    · simp [standardBasisVector, div_eq_inv_mul, hρdef]
    · intro l _ hlj
      simp [standardBasisVector, Ne.symm hlj]
    · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, sum_deriv_inversionJacobian hx, inversionMap, ← hρdef]
    congr 1
    field_simp

end Inversion

/-! ## The Kelvin transform -/

section Kelvin

variable {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
  {Ω : Set (EuclideanPoint n)}

/-- The **Kelvin transform** `K[u](x) = |x|^{2−n} u(x / |x|²)`, with `|x|^{2−n}` written
`ρ^((2 − n)/2)`, `ρ = |x|²`.  It acts on Clifford-valued functions, so coordinatewise on each
real component.  For `n = 2` it is composition with the inversion (`kelvinTransform_two`). -/
def kelvinTransform (u : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => euclideanNormSq y ^ ((2 - (n : ℝ)) / 2) • u (inversionMap y)

/-- `x / |x|² = |x|⁻² x`. -/
theorem inversionMap_eq_smul (x : EuclideanPoint n) :
    inversionMap x = (euclideanNormSq x)⁻¹ • x := by
  funext j
  simp [inversionMap, mul_comm]

/-- **The Kelvin transform is an involution** on functions on `ℝⁿ ∖ {0}`: `K(K u) = u` there. -/
theorem kelvinTransform_kelvinTransform (hx : x ≠ 0) :
    kelvinTransform (kelvinTransform u) x = u x := by
  have hρpos : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  simp only [kelvinTransform]
  rw [euclideanNormSq_inversionMap, inversionMap_inversionMap hx, smul_smul,
    Real.inv_rpow hρpos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hρpos _).ne', one_smul]

/-- In the plane the Kelvin transform is composition with the inversion: `|x|^{2−n} = 1`. -/
theorem kelvinTransform_two (u : EuclideanPoint 2 → EuclideanCliffordAlgebra 2)
    (x : EuclideanPoint 2) : kelvinTransform u x = u (inversionMap x) := by
  simp [kelvinTransform]

/-- **The Kelvin transform of a homogeneous function**: if `u` is positively homogeneous of degree
`k` along the ray through `x ≠ 0`, then `K[u](x) = |x|^{2−n−2k} u(x)`. -/
theorem kelvinTransform_of_homogeneous {k : ℝ} (hx : x ≠ 0)
    (hu : ∀ t : ℝ, 0 < t → u (t • x) = t ^ k • u x) :
    kelvinTransform u x = euclideanNormSq x ^ ((2 - (n : ℝ) - 2 * k) / 2) • u x := by
  have hρpos : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  change euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) • u (inversionMap x) = _
  rw [inversionMap_eq_smul, hu _ (inv_pos.2 hρpos), smul_smul, Real.inv_rpow hρpos.le,
    ← Real.rpow_neg hρpos.le, ← Real.rpow_add hρpos]
  congr 2
  ring

/-- **The Kelvin transform and the monogenic inversion**: `I* f (x) = (x / |x|²) K[f](x)` off the
origin.  `I*` multiplies by `x / |x|ⁿ`, `K` by `|x|^{2−n}`; the quotient is `x / |x|²`. -/
theorem smoothInversion_eq_ι_mul_kelvinTransform (hx : x ≠ 0) :
    smoothInversion u x =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (inversionMap x) * kelvinTransform u x := by
  have hρpos : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm n) (inversionMap x) =
      (euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
    rw [inversionMap_eq_smul, map_smul]
  change cauchyKernel n x * u (inversionMap x) = _
  rw [cauchyKernel_eq_smul_ι, hι]
  simp only [kelvinTransform, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [← Real.rpow_neg_one, ← Real.rpow_add hρpos]
  congr 1
  ring

/-- **The Laplacian of a Kelvin transform**, for `u` globally `C²`: off the origin,
`Δ(K u) = |x|⁻⁴ K(Δu)`. -/
theorem smoothLaplacian_kelvinTransform_apply_of_cliffordContDiff (hu : CliffordContDiff 2 u)
    (hx : x ≠ 0) :
    smoothLaplacian (kelvinTransform u) x =
      (euclideanNormSq x ^ 2)⁻¹ • kelvinTransform (smoothLaplacian u) x := by
  have hρ := euclideanNormSq_ne_zero hx
  have hC2 : ContDiffAt ℝ 2 (cliffordCoordinates fun z => u (inversionMap z)) x :=
    ContDiffAt.comp (g := cliffordCoordinates u) x (ContDiff.contDiffAt hu)
      ((contDiffAt_inversionMap hx).of_le (by simp))
  have h := smoothLaplacian_rpow_smul_apply (h := fun z => u (inversionMap z)) hx hC2
    ((2 - (n : ℝ)) / 2)
  change smoothLaplacian (fun y => euclideanNormSq y ^ ((2 - (n : ℝ)) / 2) •
    u (inversionMap y)) x = _
  rw [h, smoothLaplacian_comp_inversionMap_apply hu hx,
    smoothEuler_comp_inversionMap_apply (hu.of_le (by norm_num)) hx]
  simp only [kelvinTransform]
  have h0 : 2 * ((2 - (n : ℝ)) / 2) * (2 * ((2 - (n : ℝ)) / 2) + n - 2) = 0 := by ring
  rw [Real.rpow_sub_one hρ, h0, zero_smul, zero_add]
  module

/-- **`Δ(K u) = |x|⁻⁴ K(Δu)`** off the origin, for `u` merely `C²` near `x / |x|²`: the classical
identity behind the Kelvin transform, transported from a local `C²` extension of `u`. -/
theorem smoothLaplacian_kelvinTransform_apply (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 (cliffordCoordinates u) (inversionMap x)) :
    smoothLaplacian (kelvinTransform u) x =
      (euclideanNormSq x ^ 2)⁻¹ • kelvinTransform (smoothLaplacian u) x := by
  obtain ⟨V₀, hV₀, huV₀⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨V, hVV₀, hVo, hxV⟩ := mem_nhds_iff.1 hV₀
  obtain ⟨g, hg, hug⟩ := CliffordContDiffOn.exists_cliffordContDiff_eventuallyEq (k := 2)
    (f := u) (Ω := V) (huV₀.mono hVV₀) hVo hxV
  have hK : kelvinTransform u =ᶠ[𝓝 x] kelvinTransform g := by
    have ht : Tendsto inversionMap (𝓝 x) (𝓝 (inversionMap x)) :=
      (differentiableAt_inversionMap hx).continuousAt
    filter_upwards [ht.eventually hug] with y hy
    simp only [kelvinTransform, hy]
  rw [smoothLaplacian_congr_of_eventuallyEq hK,
    smoothLaplacian_kelvinTransform_apply_of_cliffordContDiff hg hx]
  simp only [kelvinTransform]
  rw [smoothLaplacian_congr_of_eventuallyEq hug]

/-- The Kelvin transform of a function `C²` near `x / |x|²` is `C²` near `x ≠ 0`. -/
theorem contDiffAt_kelvinTransform (hx : x ≠ 0)
    (hu : ContDiffAt ℝ 2 (cliffordCoordinates u) (inversionMap x)) :
    ContDiffAt ℝ 2 (cliffordCoordinates (kelvinTransform u)) x := by
  have hcoord : cliffordCoordinates (kelvinTransform u) = fun y =>
      euclideanNormSq y ^ ((2 - (n : ℝ)) / 2) • cliffordCoordinates u (inversionMap y) := by
    funext y
    simp [kelvinTransform, cliffordCoordinates_apply, map_smul]
  rw [hcoord]
  exact (((contDiff_euclideanNormSq (k := (⊤ : ℕ∞))).contDiffAt.of_le (by simp)).rpow_const_of_ne
    (euclideanNormSq_ne_zero hx)).smul
    (hu.comp x ((contDiffAt_inversionMap hx).of_le (by simp)))

/-- **The Kelvin transform preserves harmonicity**: if `u` is `C²` and harmonic on an open set
`Ω`, then `K u` is harmonic on the inverted set `{x ≠ 0 : x / |x|² ∈ Ω}`. -/
theorem kelvinTransform_smoothLaplacian_eqOn_zero (hΩ : IsOpen Ω)
    (hu : CliffordContDiffOn 2 u Ω) (hΔ : Set.EqOn (smoothLaplacian u) 0 Ω) :
    Set.EqOn (smoothLaplacian (kelvinTransform u)) 0 ({0}ᶜ ∩ inversionMap ⁻¹' Ω) :=
  fun x hx => by
    rw [smoothLaplacian_kelvinTransform_apply hx.1 (ContDiffOn.contDiffAt hu (hΩ.mem_nhds hx.2))]
    simp only [kelvinTransform]
    rw [hΔ hx.2]
    simp

/-- **The Kelvin transform preserves harmonicity**, against mathlib's `HarmonicOnNhd`: the
coordinate representation of `K u` is harmonic on the copy of `{x ≠ 0 : x / |x|² ∈ Ω}` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem kelvinTransform_harmonicOnNhd (hΩ : IsOpen Ω) (hu : CliffordContDiffOn 2 u Ω)
    (hΔ : Set.EqOn (smoothLaplacian u) 0 Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (kelvinTransform u))
      ((euclideanSpaceEquiv n) ⁻¹' ({0}ᶜ ∩ inversionMap ⁻¹' Ω)) := by
  have hopen : IsOpen ({0}ᶜ ∩ inversionMap ⁻¹' Ω) :=
    ContinuousOn.isOpen_inter_preimage
      (fun y hy => (differentiableAt_inversionMap hy).continuousAt.continuousWithinAt)
      isOpen_compl_singleton hΩ
  have hK : CliffordContDiffOn 2 (kelvinTransform u) ({0}ᶜ ∩ inversionMap ⁻¹' Ω) := fun y hy =>
    (contDiffAt_kelvinTransform hy.1
      (ContDiffOn.contDiffAt hu (hΩ.mem_nhds hy.2))).contDiffWithinAt
  exact fun _ hy => harmonicAt_of_smoothLaplacian_eqOn_zero hK hopen
    (kelvinTransform_smoothLaplacian_eqOn_zero hΩ hu hΔ) hy

/-! ### Harmonic polynomials -/

/-- **The Kelvin transform of a harmonic polynomial is harmonic on `ℝⁿ ∖ {0}`.** -/
theorem smoothLaplacian_kelvinTransform_realize {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) (hx : x ≠ 0) :
    smoothLaplacian
      (kelvinTransform (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p))) x =
      0 := by
  rw [smoothLaplacian_kelvinTransform_apply hx (contDiffAt_two_cliffordPolynomialRealize _ _)]
  simp [kelvinTransform, ScalarHarmonic.smoothLaplacian_realize_eq_zero hp]

/-- **`K[h_k] = |x|^{2−n−2k} h_k`** off the origin, for `h_k` homogeneous of degree `k`: the
Kelvin transform carries `H_k` onto the outer spherical harmonics of degree `k`. -/
theorem kelvinTransform_realize_eqOn_outerSphericalHarmonic {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) :
    Set.EqOn (kelvinTransform (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p)))
      (outerSphericalHarmonic n k p) {0}ᶜ := fun x hx =>
  kelvinTransform_of_homogeneous hx fun t _ => realize_ofMvPolynomial_smul_of_isHomogeneous hp t x

/-- **The Kelvin transform of a harmonic polynomial, degree by degree**: off the origin,
`K[h] = ∑ₖ |x|^{2−n−2k} hₖ` for `h = ∑ₖ hₖ` the homogeneous decomposition; each `hₖ` is harmonic
when `h` is (`ScalarHarmonic.homogeneousComponent`). -/
theorem kelvinTransform_realize_eq_sum (p : MvPolynomial (Fin n) ℝ) (hx : x ≠ 0) :
    kelvinTransform (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p)) x =
      ∑ k ∈ Finset.range (p.totalDegree + 1),
        outerSphericalHarmonic n k (MvPolynomial.homogeneousComponent k p) x := by
  have hsum : cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p) =
      ∑ k ∈ Finset.range (p.totalDegree + 1),
        cliffordPolynomialRealize n
          (CliffordPolynomial.ofMvPolynomial (MvPolynomial.homogeneousComponent k p)) := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [← ofMvPolynomialLinearMap_apply, map_sum, map_sum]
    rfl
  have hK : ∀ k, kelvinTransform (cliffordPolynomialRealize n
      (CliffordPolynomial.ofMvPolynomial (MvPolynomial.homogeneousComponent k p))) x =
      outerSphericalHarmonic n k (MvPolynomial.homogeneousComponent k p) x := fun k =>
    kelvinTransform_realize_eqOn_outerSphericalHarmonic
      (MvPolynomial.homogeneousComponent_isHomogeneous k p) hx
  rw [← Finset.sum_congr rfl fun k _ => hK k, hsum]
  simp only [kelvinTransform, Finset.sum_apply, Finset.smul_sum]

/-- **The outer spherical harmonics are the Kelvin transforms of the inner ones**: `F` is an outer
spherical harmonic of degree `k` exactly when `F = |x|^{2−n−2k} h` for an `h ∈ H_k`, and then
`F = K[h]` off the origin. -/
theorem mem_outerSphericalHarmonic_iff {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} :
    F ∈ outerSphericalHarmonicSubmodule n k ↔ ∃ p ∈ scalarHarmonicSubmodule n k,
      F = outerSphericalHarmonic n k p ∧
        Set.EqOn F (kelvinTransform
          (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p))) {0}ᶜ := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p, p.2, rfl, (kelvinTransform_realize_eqOn_outerSphericalHarmonic
      ((mem_scalarHarmonicSubmodule _).1 p.2).1).symm⟩
  · rintro ⟨p, hp, rfl, -⟩
    exact ⟨⟨p, hp⟩, rfl⟩

end Kelvin

/-! ## The Dirac operator on `ρ^b h` -/

/-- `∂ᵢ (ρ^b h) = 2 b xᵢ ρ^{b−1} h + ρ^b ∂ᵢ h` at `x ≠ 0`, `ρ = |x|²`. -/
theorem smoothPartial_rpow_smul_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hh : DifferentiableAt ℝ (cliffordCoordinates h) x)
    (b : ℝ) (i : Fin n) :
    smoothPartial i (fun y => euclideanNormSq y ^ b • h y) x =
      (2 * x i * b * euclideanNormSq x ^ (b - 1)) • h x +
        euclideanNormSq x ^ b • smoothPartial i h x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  obtain ⟨C, hC⟩ : ∃ C, C = euclideanNormSq x - x i ^ 2 := ⟨_, rfl⟩
  have hCρ : C + x i ^ 2 = euclideanNormSq x := by rw [hC]; ring
  have hρ : euclideanNormSq x ≠ 0 := euclideanNormSq_ne_zero hx
  have hline : (fun t : ℝ => euclideanCliffordCoordinateEquiv n
      (euclideanNormSq (Function.update x i t) ^ b • h (Function.update x i t)) s) =
      fun t => (C + t ^ 2) ^ b *
        euclideanCliffordCoordinateEquiv n (h (Function.update x i t)) s := by
    funext t
    rw [map_smul, Pi.smul_apply, smul_eq_mul, euclideanNormSq_update, hC]
  have hd : HasDerivAt (fun t : ℝ => (C + t ^ 2) ^ b *
      euclideanCliffordCoordinateEquiv n (h (Function.update x i t)) s) _ (x i) :=
    (hasDerivAt_rpow_quadratic (C := C) (b := b) (t := x i) (by rw [hCρ]; exact hρ)).mul
      (hasDerivAt_coord_update hh i s)
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  rw [hline, hd.deriv, hCρ, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, Function.update_eq_self]

/-- **`D(ρ^b h) = 2b ρ^{b−1} x h + ρ^b D h`** at `x ≠ 0`, `ρ = |x|²`. -/
theorem smoothDirac_rpow_smul_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hh : DifferentiableAt ℝ (cliffordCoordinates h) x)
    (b : ℝ) :
    smoothDirac (fun y => euclideanNormSq y ^ b • h y) x =
      (2 * b * euclideanNormSq x ^ (b - 1)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * h x) +
        euclideanNormSq x ^ b • smoothDirac h x := by
  simp only [smoothDirac, smoothPartial_rpow_smul_apply hx hh, smul_add, Finset.sum_add_distrib]
  congr 1
  · rw [ι_eq_sum_smul_generator, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_eq_mul, mul_smul_comm]

/-- **`(ρ^b h)∂ = 2b ρ^{b−1} h x + ρ^b (h∂)`** at `x ≠ 0`, `ρ = |x|²`. -/
theorem smoothRightDirac_rpow_smul_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hh : DifferentiableAt ℝ (cliffordCoordinates h) x)
    (b : ℝ) :
    smoothRightDirac (fun y => euclideanNormSq y ^ b • h y) x =
      (2 * b * euclideanNormSq x ^ (b - 1)) •
          (h x * CliffordAlgebra.ι (euclideanQuadraticForm n) x) +
        euclideanNormSq x ^ b • smoothRightDirac h x := by
  simp only [smoothRightDirac, smoothPartial_rpow_smul_apply hx hh, add_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [ι_eq_sum_smul_generator, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end CliffordAnalysis
