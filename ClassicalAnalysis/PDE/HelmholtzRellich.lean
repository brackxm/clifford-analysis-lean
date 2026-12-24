/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.ODE.RadialDecay
public import ClassicalAnalysis.Sphere.BallPolynomialGreen
public import ClassicalAnalysis.SphericalHarmonics.Completeness
public import ClassicalAnalysis.PotentialTheory.PolyharmonicOperators

/-!
# Rellich's lemma

Clifford-free. **Rellich's lemma** for the Helmholtz equation in `ℝᴺ`, `N ≥ 1`: for real `k ≠ 0` and
`R₀ ≥ 0`, a solution `u` of `Δu + k²u = 0` of class `C²` on `|x| > R₀`, with values in a real normed
space, with

`lim_{R → ∞} ∫_{|x| = R} |u|² dσ = lim_{R → ∞} R^{N−1} ∫_{S^{N−1}} |u(Rω)|² dσ(ω) = 0`,

vanishes on `|x| > R₀` (`eq_zero_of_helmholtz_of_tendsto_sphere`); in particular when
`u = o(|x|^{−(N−1)/2})` uniformly in the direction (`eq_zero_of_helmholtz_of_decay`).

The proof is the classical one, by spherical harmonics, with no Bessel function:

* for a homogeneous harmonic polynomial `P` of degree `ℓ`, the coefficient
  `c(r) = ∫_S u(rω) P(ω) dσ` solves `c'' + ((N − 1)/r) c' + (k² − ℓ(ℓ + N − 2)/r²) c = 0` on
  `(R₀, ∞)` (`hasDerivAt_sphereCoeff_deriv`): the flux of `P ∇u − u ∇P` through the sphere of
  radius `r` is `r^{N−1}(r^ℓ c'(r) − ℓ r^{ℓ−1} c(r))` (homogeneity of `P`), and its derivative is
  `r^{N−1} ∫_S (PΔu − uΔP)(rω) dσ = −k² r^{N−1+ℓ} c(r)` (`hasDerivAt_sphereFlux`,
  `ballDiv_green`);
* `r^{N−1} c(r)² ≤ ∫_S P² · r^{N−1} ∫_S u(rω)² dσ → 0` (Cauchy–Schwarz on the sphere), so
  `c = 0` on `(R₀, ∞)` by the energy argument of `ODE/RadialDecay.lean`
  (`eqOn_zero_of_radial_coeff_tendsto`);
* every polynomial agrees on the sphere with a sum of homogeneous harmonics
  (`exists_harmonic_scalarSphereRestrict_eq`) and the polynomials are uniformly dense in
  `C(S^{N−1})` (`denseRange_sphereRestrictAlgHom`), so `∫_S u(rω)² dσ = 0` and `u = 0` on the
  sphere of radius `r`.

The vector-valued form follows by the continuous linear functionals, which commute with `Δ`.
Recalled in [ABBDeSS12b, Remark 2], with a reference to McIntosh–Mitrea, Lemma 8.1.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory MvPolynomial
open scoped Laplacian
open InnerProductSpace

namespace ClassicalAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)

/-! ## Laplacians in coordinates -/

/-- `Δf = ∑ᵢ D²f(eᵢ, eᵢ)` in the standard basis. -/
private theorem laplacian_eq_sum_single (f : 𝔼 → ℝ) (x : 𝔼) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  simp [laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun (Fin N) ℝ) f x,
    EuclideanSpace.basisFun_apply]

/-- **Green's field**: `div(f ∇g − g ∇f) = f Δg − g Δf` for `f`, `g` of class `C²` at `x`. -/
theorem ballDiv_green {f g : 𝔼 → ℝ} {x : 𝔼} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    ballDiv (fun y => f y • fderiv ℝ g y - g y • fderiv ℝ f y) x = f x * Δ g x - g x * Δ f x := by
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF := (hf1.hasFDerivAt.smul hDg.hasFDerivAt).sub (hg1.hasFDerivAt.smul hDf.hasFDerivAt)
  rw [ballDiv, show (fun y => f y • fderiv ℝ g y - g y • fderiv ℝ f y) =
    (f • fderiv ℝ g - g • fderiv ℝ f) from rfl, hF.fderiv, laplacian_eq_sum_single,
    laplacian_eq_sum_single, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- **A polynomial function has the Laplacian of the polynomial**: `Δ P = (ΔP)` as functions. -/
theorem laplacian_ballPoly (p : MvPolynomial (Fin N) ℝ) (x : 𝔼) :
    Δ (ballPoly p) x = ballPoly (scalarLaplacian p) x := by
  have hD : fderiv ℝ (ballPoly p) = polyField fun i => pderiv i p :=
    funext fun y => (hasFDerivAt_ballPoly p y).fderiv
  rw [laplacian_eq_sum_single, hD, scalarLaplacian_apply, ← ballDiv_polyField]
  rfl

/-- `P(r x) = r^ℓ P(x)` for `P` homogeneous of degree `ℓ`. -/
theorem ballPoly_smul_of_isHomogeneous {p : MvPolynomial (Fin N) ℝ} {ℓ : ℕ} (hp : p.IsHomogeneous ℓ)
    (r : ℝ) (x : 𝔼) : ballPoly p (r • x) = r ^ ℓ * ballPoly p x := by
  simp only [ballPoly, map_smul]
  exact mvPolynomial_eval_smul_of_isHomogeneous hp r _

/-! ## The coefficients of a solution in a spherical harmonic -/

/-- `(∫ f g)² ≤ ∫ f² ∫ g²` on the sphere, for continuous `f`, `g`. -/
private theorem sq_integral_mul_le {f g : unitSphere N → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ ω, f ω * g ω ∂sphereMeasure N) ^ 2 ≤
      (∫ ω, f ω ^ 2 ∂sphereMeasure N) * ∫ ω, g ω ^ 2 ∂sphereMeasure N := by
  have hi : ∀ {φ : unitSphere N → ℝ}, Continuous φ → Integrable φ (sphereMeasure N) :=
    integrable_sphereMeasure_of_continuous
  have h := discrim_le_zero (K := ℝ) (a := ∫ ω, g ω ^ 2 ∂sphereMeasure N)
    (b := 2 * ∫ ω, f ω * g ω ∂sphereMeasure N) (c := ∫ ω, f ω ^ 2 ∂sphereMeasure N) fun t => by
      have h0 : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂sphereMeasure N :=
        integral_nonneg fun ω => sq_nonneg _
      have e : ∫ ω, (f ω + t * g ω) ^ 2 ∂sphereMeasure N = (∫ ω, g ω ^ 2 ∂sphereMeasure N) * (t * t) +
          2 * (∫ ω, f ω * g ω ∂sphereMeasure N) * t + ∫ ω, f ω ^ 2 ∂sphereMeasure N := by
        have e1 : (fun ω => (f ω + t * g ω) ^ 2) =
            fun ω => (t * t) * g ω ^ 2 + (2 * t) * (f ω * g ω) + f ω ^ 2 := funext fun ω => by ring
        rw [e1, integral_add (hi (by fun_prop)) (hi (by fun_prop)),
          integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const_mul]
        ring
      linarith
  rw [discrim] at h
  nlinarith

/-- The coefficient `c(r) = ∫_S u(rω) P(ω) dσ`. -/
private def sphereCoeff (u : 𝔼 → ℝ) (p : MvPolynomial (Fin N) ℝ) (r : ℝ) : ℝ :=
  ∫ ω, u (r • (ω : 𝔼)) * ballPoly p ω ∂sphereMeasure N

/-- Its derivative `∫_S ∂_r u(rω) P(ω) dσ`. -/
private def sphereCoeffDeriv (u : 𝔼 → ℝ) (p : MvPolynomial (Fin N) ℝ) (r : ℝ) : ℝ :=
  ∫ ω, fderiv ℝ u (r • (ω : 𝔼)) ω * ballPoly p ω ∂sphereMeasure N

private theorem continuous_ballPoly_sphere (q : MvPolynomial (Fin N) ℝ) :
    Continuous fun ω : unitSphere N => ballPoly q ω :=
  (continuous_ballPoly q).comp continuous_subtype_val

section Coefficients

variable {u : EuclideanSpace ℝ (Fin N) → ℝ} {k R₀ : ℝ} {p : MvPolynomial (Fin N) ℝ} {ℓ : ℕ}

private theorem isOpen_exterior (R₀ : ℝ) : IsOpen {x : 𝔼 | R₀ < ‖x‖} :=
  isOpen_lt continuous_const continuous_norm

private theorem smul_mem_exterior (hR₀ : 0 ≤ R₀) {t : ℝ} (ht : R₀ < t) (ω : unitSphere N) :
    t • (ω : 𝔼) ∈ {x : 𝔼 | R₀ < ‖x‖} := by
  show R₀ < ‖t • (ω : 𝔼)‖
  rwa [norm_smul_coe_unitSphere (by linarith)]

private theorem continuous_smul_coe {t : ℝ} : Continuous fun ω : unitSphere N => t • (ω : 𝔼) := by
  fun_prop

/-- `c' = ∫_S ∂_r u(rω) P(ω) dσ`. -/
private theorem hasDerivAt_sphereCoeff (hR₀ : 0 ≤ R₀) (hu : ContDiffOn ℝ 2 u {x : 𝔼 | R₀ < ‖x‖})
    {r : ℝ} (hr : R₀ < r) : HasDerivAt (sphereCoeff u p) (sphereCoeffDeriv u p r) r := by
  have hU := isOpen_exterior (N := N) R₀
  have hδ : 0 < (r - R₀) / 2 := by linarith
  have hmem : ∀ t ∈ closedBall r ((r - R₀) / 2), R₀ < t := fun t ht => by
    rw [mem_closedBall, Real.dist_eq, abs_le] at ht; linarith [ht.1]
  have hDc : ContinuousOn (fderiv ℝ u) {x : 𝔼 | R₀ < ‖x‖} :=
    hu.continuousOn_fderiv_of_isOpen hU (by norm_num)
  refine hasDerivAt_sphereIntegral (n := N) (K := fun t ω => u (t • (ω : 𝔼)) * ballPoly p ω)
    (K' := fun t ω => fderiv ℝ u (t • (ω : 𝔼)) ω * ballPoly p ω) hδ (fun t ht => ?_) ?_ ?_
  · exact (hu.continuousOn.comp_continuous continuous_smul_coe fun ω =>
      smul_mem_exterior hR₀ (hmem t (ball_subset_closedBall ht)) ω).mul
      ((continuous_ballPoly p).comp continuous_subtype_val)
  · have hx : Continuous fun q : ℝ × unitSphere N => q.1 • (q.2 : 𝔼) := by fun_prop
    refine ContinuousOn.mul ?_ ((continuous_ballPoly p).comp (by fun_prop)).continuousOn
    exact (hDc.comp hx.continuousOn fun q (hq : q ∈ closedBall r ((r - R₀) / 2) ×ˢ univ) =>
      smul_mem_exterior hR₀ (hmem q.1 hq.1) q.2).clm_apply
      (by fun_prop)
  · intro t ht ω
    have hS := smul_mem_exterior hR₀ (hmem t (ball_subset_closedBall ht)) ω
    have hd : DifferentiableAt ℝ u (t • (ω : 𝔼)) :=
      (hu.contDiffAt (hU.mem_nhds hS)).differentiableAt (by norm_num)
    have := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const (ω : 𝔼))
    rw [one_smul] at this
    exact this.mul_const _

/-- `(n : ℝ) r^{n−1} = n rⁿ / r`. -/
private theorem natCast_mul_pow_pred (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (n : ℝ) * r ^ (n - 1) = n * r ^ n / r := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; field_simp

/-- **The flux identity**: `r^{N−1} r^ℓ (c'(r) − ℓ c(r)/r)` has derivative `−k² r^{N−1} r^ℓ c(r)`. -/
private theorem hasDerivAt_sphereCoeff_flux (hN : 0 < N) (hR₀ : 0 ≤ R₀)
    (hu : ContDiffOn ℝ 2 u {x : 𝔼 | R₀ < ‖x‖}) (hH : ∀ x : 𝔼, R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0)
    (hp : p.IsHomogeneous ℓ) (hΔ : scalarLaplacian p = 0) {r : ℝ} (hr : R₀ < r) :
    HasDerivAt (fun r => r ^ (N - 1) * r ^ ℓ * (sphereCoeffDeriv u p r - ℓ * sphereCoeff u p r / r))
      (-(k ^ 2 * (r ^ (N - 1) * r ^ ℓ * sphereCoeff u p r))) r := by
  have hU := isOpen_exterior (N := N) R₀
  set F : 𝔼 → 𝔼 →L[ℝ] ℝ := fun y => ballPoly p y • fderiv ℝ u y - u y • fderiv ℝ (ballPoly p) y
    with hFdef
  have hF : ContDiffOn ℝ 1 F {x : 𝔼 | R₀ < ‖x‖} :=
    ((contDiff_ballPoly p).contDiffOn.smul (hu.fderiv_of_isOpen (m := 1) hU (by norm_num))).sub
      ((hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).smul
        ((contDiff_ballPoly p (k := 2)).fderiv_right (m := 1) (by norm_num)).contDiffOn)
  have hr0 : 0 < r := by linarith
  have h := hasDerivAt_sphereFlux hN hU hF (a := (R₀ + r) / 2) (b := r + 1) (r := r) (by linarith)
    ⟨by linarith, by linarith⟩ fun x (hx : ‖x‖ ∈ Icc ((R₀ + r) / 2) (r + 1)) =>
      show R₀ < ‖x‖ by linarith [hx.1]
  -- the derivative
  have hdiv : ∀ ω : unitSphere N, ballDiv F (r • (ω : 𝔼)) =
      -(k ^ 2 * (r ^ ℓ * (u (r • (ω : 𝔼)) * ballPoly p ω))) := fun ω => by
    have hS := smul_mem_exterior hR₀ hr ω
    rw [ballDiv_green (contDiff_ballPoly p).contDiffAt (hu.contDiffAt (hU.mem_nhds hS)),
      laplacian_ballPoly, hΔ, ballPoly_zero, ballPoly_smul_of_isHomogeneous hp,
      show Δ u (r • (ω : 𝔼)) = -(k ^ 2 * u (r • (ω : 𝔼))) by linarith [hH _ hS]]
    ring
  simp only [hdiv] at h
  rw [integral_neg, integral_const_mul, integral_const_mul, smul_eq_mul] at h
  -- the flux
  have hflux : ∀ s, R₀ < s → sphereFlux F s =
      s ^ (N - 1) * s ^ ℓ * (sphereCoeffDeriv u p s - ℓ * sphereCoeff u p s / s) := fun s hs => by
    have hs0 : s ≠ 0 := by linarith
    have hE : ∀ ω : unitSphere N, fderiv ℝ (ballPoly p) (s • (ω : 𝔼)) ω =
        ℓ * s ^ ℓ / s * ballPoly p ω := fun ω => by
      have h1 := ((contDiff_ballPoly p (k := 1)).differentiable (by norm_num) (s • (ω : 𝔼))
        ).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).smul_const (ω : 𝔼))
      rw [one_smul] at h1
      have h2 : HasDerivAt (fun t : ℝ => ballPoly p (t • (ω : 𝔼)))
          (ℓ * s ^ (ℓ - 1) * ballPoly p ω) s := by
        have := (hasDerivAt_pow ℓ s).mul_const (ballPoly p ω)
        exact this.congr_of_eventuallyEq (Eventually.of_forall fun t =>
          ballPoly_smul_of_isHomogeneous hp t ω)
      rw [h1.unique h2, natCast_mul_pow_pred ℓ hs0]
    have hci : ∀ {φ : unitSphere N → ℝ}, Continuous φ → Integrable φ (sphereMeasure N) :=
      integrable_sphereMeasure_of_continuous
    have hU' : ∀ ω : unitSphere N, s • (ω : 𝔼) ∈ {x : 𝔼 | R₀ < ‖x‖} := smul_mem_exterior hR₀ hs
    have hc1 : Continuous fun ω : unitSphere N => fderiv ℝ u (s • (ω : 𝔼)) ω * ballPoly p ω :=
      ((hu.continuousOn_fderiv_of_isOpen hU (by norm_num)).comp_continuous continuous_smul_coe hU'
        |>.clm_apply continuous_subtype_val).mul (continuous_ballPoly_sphere p)
    have hc2 : Continuous fun ω : unitSphere N => u (s • (ω : 𝔼)) * ballPoly p ω :=
      (hu.continuousOn.comp_continuous continuous_smul_coe hU').mul
        ((continuous_ballPoly p).comp continuous_subtype_val)
    have hpt : ∀ ω : unitSphere N, s ^ (N - 1) • F (s • (ω : 𝔼)) ω =
        (s ^ (N - 1) * s ^ ℓ) * (fderiv ℝ u (s • (ω : 𝔼)) ω * ballPoly p ω) -
          (s ^ (N - 1) * s ^ ℓ * ℓ / s) * (u (s • (ω : 𝔼)) * ballPoly p ω) := fun ω => by
      simp only [hFdef, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hE, ballPoly_smul_of_isHomogeneous hp]
      field_simp
    rw [sphereFlux, integral_congr_ae (Eventually.of_forall hpt),
      integral_sub ((hci hc1).const_mul _) ((hci hc2).const_mul _),
      integral_const_mul, integral_const_mul]
    simp only [sphereCoeff, sphereCoeffDeriv]
    field_simp
  refine h.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr] with s hs using (hflux s hs).symm
  · simp only [sphereCoeff]; ring

/-- **The radial equation of a coefficient**:
`c'' = −((N − 1)/r) c' − (k² − ℓ(ℓ + N − 2)/r²) c`, with `N − 2` written `(N − 1) − 1`. -/
private theorem hasDerivAt_sphereCoeff_deriv (hN : 0 < N) (hR₀ : 0 ≤ R₀)
    (hu : ContDiffOn ℝ 2 u {x : 𝔼 | R₀ < ‖x‖}) (hH : ∀ x : 𝔼, R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0)
    (hp : p.IsHomogeneous ℓ) (hΔ : scalarLaplacian p = 0) {r : ℝ} (hr : R₀ < r) :
    HasDerivAt (sphereCoeffDeriv u p)
      (-(((N - 1 : ℕ) : ℝ) / r) * sphereCoeffDeriv u p r -
        (k ^ 2 - ℓ * (ℓ + ((N - 1 : ℕ) : ℝ) - 1) / r ^ 2) * sphereCoeff u p r) r := by
  have hr0 : 0 < r := by linarith
  set A := fun r => r ^ (N - 1) * r ^ ℓ * (sphereCoeffDeriv u p r - ℓ * sphereCoeff u p r / r)
    with hA
  have hAd := hasDerivAt_sphereCoeff_flux hN hR₀ hu hH hp hΔ hr
  have hg : HasDerivAt (fun r : ℝ => r ^ (N - 1) * r ^ ℓ)
      ((N - 1 : ℕ) * r ^ (N - 1) / r * r ^ ℓ + r ^ (N - 1) * (ℓ * r ^ ℓ / r)) r := by
    have := (hasDerivAt_pow (N - 1) r).mul (hasDerivAt_pow ℓ r)
    rwa [natCast_mul_pow_pred _ hr0.ne', natCast_mul_pow_pred _ hr0.ne'] at this
  have hgr : r ^ (N - 1) * r ^ ℓ ≠ 0 := by positivity
  have hq := (hAd.div hg hgr).add
    (((hasDerivAt_sphereCoeff (p := p) hR₀ hu hr).const_mul (ℓ : ℝ)).div (hasDerivAt_id r) hr0.ne')
  have heq : (fun s => A s / (s ^ (N - 1) * s ^ ℓ) + ℓ * sphereCoeff u p s / id s) =ᶠ[𝓝 r]
      sphereCoeffDeriv u p := by
    filter_upwards [lt_mem_nhds hr0] with s hs
    have : s ^ (N - 1) * s ^ ℓ ≠ 0 := by positivity
    simp only [hA, id]
    field_simp
    ring
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- **Each coefficient vanishes**: `∫_S u(rω) P(ω) dσ = 0` for `r > R₀` and every homogeneous
harmonic `P`. -/
private theorem sphereCoeff_eq_zero (hN : 0 < N) (hk : k ≠ 0) (hR₀ : 0 ≤ R₀)
    (hu : ContDiffOn ℝ 2 u {x : 𝔼 | R₀ < ‖x‖}) (hH : ∀ x : 𝔼, R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0)
    (hL : Tendsto (fun R => R ^ (N - 1) * ∫ ω, u (R • (ω : 𝔼)) ^ 2 ∂sphereMeasure N) atTop (𝓝 0))
    (hp : p.IsHomogeneous ℓ) (hΔ : scalarLaplacian p = 0) {r : ℝ} (hr : R₀ < r) :
    sphereCoeff u p r = 0 := by
  refine eqOn_zero_of_radial_coeff_tendsto (a := ((N - 1 : ℕ) : ℝ)) hk hR₀
    (fun s hs => hasDerivAt_sphereCoeff hR₀ hu hs)
    (fun s hs => hasDerivAt_sphereCoeff_deriv hN hR₀ hu hH hp hΔ hs) ?_ r hr
  set B := ∫ ω, ballPoly p ω ^ 2 ∂sphereMeasure N
  have hlim : Tendsto (fun R => B * (R ^ (N - 1) * ∫ ω, u (R • (ω : 𝔼)) ^ 2 ∂sphereMeasure N))
      atTop (𝓝 0) := by simpa using hL.const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    positivity
  · filter_upwards [eventually_gt_atTop R₀] with s hs
    have hs0 : 0 ≤ s := by linarith
    rw [Real.rpow_natCast]
    have hcs := sq_integral_mul_le (hu.continuousOn.comp_continuous continuous_smul_coe
      (smul_mem_exterior hR₀ hs)) ((continuous_ballPoly p).comp continuous_subtype_val)
    simp only [Function.comp_def] at hcs
    calc s ^ (N - 1) * sphereCoeff u p s ^ 2
        ≤ s ^ (N - 1) * ((∫ ω, u (s • (ω : 𝔼)) ^ 2 ∂sphereMeasure N) * B) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = B * (s ^ (N - 1) * ∫ ω, u (s • (ω : 𝔼)) ^ 2 ∂sphereMeasure N) := by ring

end Coefficients

/-! ## Rellich's lemma -/

/-- **Rellich's lemma**, real-valued. -/
private theorem eq_zero_of_helmholtz_of_tendsto_sphere_real (hN : 0 < N) {k R₀ : ℝ} (hk : k ≠ 0)
    (hR₀ : 0 ≤ R₀) {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ 2 u {x : 𝔼 | R₀ < ‖x‖})
    (hH : ∀ x : 𝔼, R₀ < ‖x‖ → Δ u x + k ^ 2 * u x = 0)
    (hL : Tendsto (fun R => R ^ (N - 1) * ∫ ω, u (R • (ω : 𝔼)) ^ 2 ∂sphereMeasure N) atTop (𝓝 0))
    {x : 𝔼} (hx : R₀ < ‖x‖) : u x = 0 := by
  set r := ‖x‖
  have hr0 : 0 < r := by linarith
  have hU' : ∀ ω : unitSphere N, r • (ω : 𝔼) ∈ {x : 𝔼 | R₀ < ‖x‖} := smul_mem_exterior hR₀ hx
  set f : unitSphere N → ℝ := fun ω => u (r • (ω : 𝔼)) with hf
  have hfc : Continuous f := hu.continuousOn.comp_continuous continuous_smul_coe hU'
  have hi : ∀ {φ : unitSphere N → ℝ}, Continuous φ → Integrable φ (sphereMeasure N) :=
    integrable_sphereMeasure_of_continuous
  -- the coefficient functional vanishes on all polynomials
  set Φ : MvPolynomial (Fin N) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => ∫ ω, f ω * ballPoly q ω ∂sphereMeasure N
      map_add' := fun q q' => by
        simp only [ballPoly_add, mul_add]
        exact integral_add (hi (hfc.mul (continuous_ballPoly_sphere q)))
          (hi (hfc.mul (continuous_ballPoly_sphere q')))
      map_smul' := fun c q => by
        simp only [ballPoly_smul, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; funext ω; ring } with hΦ
  have hΦa : ∀ q, Φ q = ∫ ω, f ω * ballPoly q ω ∂sphereMeasure N := fun q => rfl
  have hharm : ∀ ℓ, scalarHarmonicSubmodule N ℓ ≤ LinearMap.ker Φ := fun ℓ q hq => by
    obtain ⟨hqh, hqΔ⟩ := (mem_scalarHarmonicSubmodule _).1 hq
    exact sphereCoeff_eq_zero hN hk hR₀ hu hH hL hqh hqΔ hx
  have hpoly : ∀ q : MvPolynomial (Fin N) ℝ, ∫ ω, f ω * ballPoly q ω ∂sphereMeasure N = 0 :=
    fun q => by
      obtain ⟨q', hq', hqq⟩ := exists_harmonic_scalarSphereRestrict_eq q
      have h0 : Φ q' = 0 := (iSup_le fun ℓ => iSup_le fun _ => hharm ℓ :
        (⨆ (ℓ : ℕ) (_ : ℓ ≤ q.totalDegree), scalarHarmonicSubmodule N ℓ) ≤ LinearMap.ker Φ) hq'
      rw [hΦa] at h0
      rw [← h0]
      congr 1; funext ω
      rw [← scalarSphereRestrict_eq_ballPoly, ← scalarSphereRestrict_eq_ballPoly, hqq]
  -- `∫ f² = 0` by density
  have hint : ∫ ω, f ω ^ 2 ∂sphereMeasure N ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set C := ∫ ω, |f ω| ∂sphereMeasure N
    have hC : 0 ≤ C := integral_nonneg fun ω => abs_nonneg _
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp (denseRange_sphereRestrictAlgHom (n := N))
      ⟨f, hfc⟩ (ε / (C + 1)) (by positivity)
    have hpt : ∀ ω, |f ω - ballPoly q ω| ≤ ε / (C + 1) := fun ω => by
      have := (ContinuousMap.dist_apply_le_dist ω (f := ⟨f, hfc⟩)
        (g := sphereRestrictAlgHom N q)).trans hq.le
      rwa [Real.dist_eq, sphereRestrictAlgHom_apply, scalarSphereRestrict_eq_ballPoly] at this
    have hYq := continuous_ballPoly_sphere q
    have e : ∫ ω, f ω ^ 2 ∂sphereMeasure N = ∫ ω, f ω * (f ω - ballPoly q ω) ∂sphereMeasure N := by
      simp only [mul_sub]
      rw [integral_sub (hi (φ := fun ω => f ω * f ω) (hfc.mul hfc))
        (hi (φ := fun ω => f ω * ballPoly q ω) (hfc.mul hYq)), hpoly q, sub_zero]
      congr 1; funext ω; ring
    rw [e, zero_add]
    calc ∫ ω, f ω * (f ω - ballPoly q ω) ∂sphereMeasure N
        ≤ ∫ ω, |f ω| * (ε / (C + 1)) ∂sphereMeasure N := by
          refine integral_mono (hi (hfc.mul (hfc.sub hYq))) (hi (hfc.abs.mul continuous_const))
            fun ω => ?_
          calc f ω * (f ω - ballPoly q ω) ≤ |f ω * (f ω - ballPoly q ω)| := le_abs_self _
            _ = |f ω| * |f ω - ballPoly q ω| := abs_mul _ _
            _ ≤ |f ω| * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (hpt ω) (abs_nonneg _)
      _ = C * (ε / (C + 1)) := integral_mul_const _ _
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hzero : (fun ω => f ω ^ 2) = 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) (hi (hfc.pow 2))).1
      (le_antisymm hint (integral_nonneg fun ω => sq_nonneg _))
    exact (Continuous.ae_eq_iff_eq (sphereMeasure N) (hfc.pow 2) continuous_const).1 hae
  have hω : r⁻¹ • x ∈ unitSphere N := by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr0.ne']
  have h := congrFun hzero ⟨r⁻¹ • x, hω⟩
  simp only [hf, Pi.zero_apply, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul,
    pow_eq_zero_iff two_ne_zero] at h
  exact h

/-- **Rellich's lemma** [ABBDeSS12b, Remark 2], McIntosh–Mitrea, Lemma 8.1: for `N ≥ 1`, real
`k ≠ 0` and `R₀ ≥ 0`, a solution of `Δu + k²u = 0` of class `C²` on `|x| > R₀`, with values in a
real normed space, for which `∫_{|x| = R} |u|² dσ = R^{N−1} ∫_{S^{N−1}} |u(Rω)|² dσ(ω) → 0` as
`R → ∞`, vanishes on `|x| > R₀`. -/
theorem eq_zero_of_helmholtz_of_tendsto_sphere {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hN : 0 < N) {k R₀ : ℝ} (hk : k ≠ 0) (hR₀ : 0 ≤ R₀) {u : 𝔼 → V}
    (hu : ContDiffOn ℝ 2 u {x : 𝔼 | R₀ < ‖x‖})
    (hH : ∀ x : 𝔼, R₀ < ‖x‖ → Δ u x + (k ^ 2) • u x = 0)
    (hL : Tendsto (fun R => R ^ (N - 1) * ∫ ω, ‖u (R • (ω : 𝔼))‖ ^ 2 ∂sphereMeasure N) atTop
      (𝓝 0)) {x : 𝔼} (hx : R₀ < ‖x‖) : u x = 0 := by
  have hU := isOpen_exterior (N := N) R₀
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_
  refine eq_zero_of_helmholtz_of_tendsto_sphere_real hN hk hR₀ (u := l ∘ u)
    (l.contDiff.comp_contDiffOn hu) (fun y hy => ?_) ?_ hx
  · rw [(hu.contDiffAt (hU.mem_nhds hy)).laplacian_CLM_comp_left, Function.comp_apply,
      Function.comp_apply, ← smul_eq_mul, ← map_smul, ← map_add, hH y hy, map_zero]
  · have hlim : Tendsto (fun R => ‖l‖ ^ 2 *
        (R ^ (N - 1) * ∫ ω, ‖u (R • (ω : 𝔼))‖ ^ 2 ∂sphereMeasure N)) atTop (𝓝 0) := by
      simpa using hL.const_mul (‖l‖ ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with s hs
      exact mul_nonneg (by positivity) (integral_nonneg fun ω => sq_nonneg _)
    · filter_upwards [eventually_gt_atTop R₀] with s hs
      have hs0 : 0 < s := by linarith
      have hcu : Continuous fun ω : unitSphere N => u (s • (ω : 𝔼)) :=
        hu.continuousOn.comp_continuous continuous_smul_coe (smul_mem_exterior hR₀ hs)
      have hpt : ∀ ω : unitSphere N,
          (l ∘ u) (s • (ω : 𝔼)) ^ 2 ≤ ‖l‖ ^ 2 * ‖u (s • (ω : 𝔼))‖ ^ 2 := fun ω => by
        have := l.le_opNorm (u (s • (ω : 𝔼)))
        rw [Function.comp_apply, ← sq_abs, ← Real.norm_eq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      have hint := integral_mono (μ := sphereMeasure N)
        (f := fun ω : unitSphere N => (l ∘ u) (s • (ω : 𝔼)) ^ 2)
        (g := fun ω : unitSphere N => ‖l‖ ^ 2 * ‖u (s • (ω : 𝔼))‖ ^ 2)
        (integrable_sphereMeasure_of_continuous ((l.continuous.comp hcu).pow 2))
        (integrable_sphereMeasure_of_continuous (continuous_const.mul (hcu.norm.pow 2))) hpt
      rw [integral_const_mul] at hint
      calc s ^ (N - 1) * ∫ ω, (l ∘ u) (s • (ω : 𝔼)) ^ 2 ∂sphereMeasure N
          ≤ s ^ (N - 1) * (‖l‖ ^ 2 * ∫ ω, ‖u (s • (ω : 𝔼))‖ ^ 2 ∂sphereMeasure N) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ‖l‖ ^ 2 * (s ^ (N - 1) * ∫ ω, ‖u (s • (ω : 𝔼))‖ ^ 2 ∂sphereMeasure N) := by ring

/-- **Rellich's lemma for `u = o(|x|^{−(N−1)/2})`**: a solution of `Δu + k²u = 0` on `|x| > R₀` with
`|u(x)|² |x|^{N−1} → 0` as `|x| → ∞` vanishes there. -/
theorem eq_zero_of_helmholtz_of_decay {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hN : 0 < N) {k R₀ : ℝ} (hk : k ≠ 0) (hR₀ : 0 ≤ R₀) {u : 𝔼 → V}
    (hu : ContDiffOn ℝ 2 u {x : 𝔼 | R₀ < ‖x‖})
    (hH : ∀ x : 𝔼, R₀ < ‖x‖ → Δ u x + (k ^ 2) • u x = 0)
    (hdec : ∀ ε > 0, ∃ R, ∀ x : 𝔼, R ≤ ‖x‖ → ‖u x‖ ^ 2 * ‖x‖ ^ (N - 1) ≤ ε)
    {x : 𝔼} (hx : R₀ < ‖x‖) : u x = 0 := by
  refine eq_zero_of_helmholtz_of_tendsto_sphere hN hk hR₀ hu hH ?_ hx
  set σ := (sphereMeasure N).real univ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := hdec (ε / (2 * (σ + 1))) (by positivity)
  refine ⟨max R 1, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_of_max_le_right hs
  have hsR : R ≤ s := le_of_max_le_left hs
  have hs0 : 0 < s := by linarith
  have hb : ∀ ω : unitSphere N, s ^ (N - 1) * ‖u (s • (ω : 𝔼))‖ ^ 2 ≤ ε / (2 * (σ + 1)) :=
    fun ω => by
      have := hR (s • (ω : 𝔼)) (by rw [norm_smul_coe_unitSphere hs0.le]; exact hsR)
      rw [norm_smul_coe_unitSphere hs0.le] at this
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun ω => sq_nonneg _)), ← integral_const_mul]
  calc ∫ ω, s ^ (N - 1) * ‖u (s • (ω : 𝔼))‖ ^ 2 ∂sphereMeasure N
      ≤ ∫ _ω, ε / (2 * (σ + 1)) ∂sphereMeasure N := integral_mono_of_nonneg
        (Eventually.of_forall fun ω => by positivity) (integrable_const _)
        (Eventually.of_forall hb)
    _ = σ * (ε / (2 * (σ + 1))) := by rw [integral_const, smul_eq_mul]
    _ < ε := by
        have hσ : 0 ≤ σ := measureReal_nonneg
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end ClassicalAnalysis
