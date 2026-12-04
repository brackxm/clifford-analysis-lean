/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.FunkHeckeContinuous
public import CliffordAnalysis.Smooth.ComplexCliffordCoordinates
public import CliffordAnalysis.Spherical.MonogenicKernel

/-!
# The Funk–Hecke theorem in space

[BDeSS10b, Theorem 1 and Corollary 1, pp. 3–4].  For a spherical harmonic `S_k` of degree `k`
(the restriction of a homogeneous harmonic polynomial `p`, so that `S_k(x/|x|) = p(x)/|x|ᵏ`), a
radial factor `g` and a profile `f` in `t = ⟨x/|x|, η⟩`, `η ∈ S^{m−1}`:

`∫_{ℝᵐ} g(r) f(t) S_k(ω) dV(x) = A_{m−1} (∫₀^∞ g(r) r^{m−1} dr) (∫_{−1}^{1} f(t) (1 − t²)^{(m−3)/2}
P_{k,m}(t) dt) S_k(η)`,

`A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)` the area of `S^{m−2}`, `P_{k,m}` the Legendre polynomial of
degree `k` in `ℝᵐ` (`legendreSpace`: `C_k^{(m−2)/2}/C_k^{(m−2)/2}(1)` for `m ≥ 3`, Chebyshev's
`T_k` for `m = 2`).  The proof is polar integration (`ClassicalAnalysis/Sphere/Polar.lean`,
`integral_eq_integral_unitSphere_prod`, carried to `EuclideanSpace ℝ (Fin m)`) and the Funk–Hecke
formula on the sphere (`Spherical/FunkHecke.lean`, `Spherical/FunkHeckeContinuous.lean`).

## Main results

* `integral_funkHecke_space` — **Theorem 1**; `integral_funkHecke_space_eq_zero` — **Corollary 1**.
* `integral_profile_smul_realize` — the form used in §4.3: for a Clifford polynomial `P`,
  homogeneous of degree `j` and harmonic, and a profile `F(r, t)`,
  `∫ F(|x|, ⟨x, η⟩/|x|) P(x) dx = (∫₀^∞ r^{m−1+j} λ_j(F(r, ·)) dr) P(η)`, `λ_j` the Funk–Hecke
  coefficient (`funkHeckeCoefficient`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Polynomial
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **The Legendre polynomial `P_{k,m}` of degree `k` in `ℝᵐ`**: `C_k^{(m−2)/2}/C_k^{(m−2)/2}(1)`
for `m ≥ 3`, Chebyshev's `T_k` for `m = 2`. -/
def legendreSpace (m k : ℕ) : ℝ[X] :=
  if m = 2 then Polynomial.Chebyshev.T ℝ k else
    C ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1)⁻¹ *
      gegenbauerPolynomial (((m : ℝ) - 2) / 2) k

/-! ## Polar coordinates on `EuclideanSpace ℝ (Fin m)` -/

section Polar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Polar coordinates on `EuclideanSpace ℝ (Fin m)`**, `m ≥ 1`, for an arbitrary integrand:
`∫ g = ∫_{S^{m−1} × (0, ∞)} g(rω) d(σ × r^{m−1} dr)`; `integral_eq_integral_unitSphere_prod`
transported along `euclideanSpaceEquiv`.  No integrability hypothesis. -/
theorem integral_euclideanSpace_eq_integral_unitSphere_prod (hm : 0 < m) (g : E → V) :
    ∫ y, g y = ∫ p : unitSphere m × Ioi (0 : ℝ), g (p.2.1 • (p.1 : E))
      ∂(sphereMeasure m).prod (Measure.volumeIoiPow (m - 1)) := by
  have h := integral_eq_integral_unitSphere_prod hm fun y => g ((euclideanSpaceEquiv m).symm y)
  rw [← integral_euclideanSpaceEquiv] at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply, map_smul] using h

omit [NormedSpace ℝ V] in
/-- Integrability on `EuclideanSpace ℝ (Fin m)` is integrability on `S^{m−1} × (0, ∞)` for
`σ × r^{m−1} dr`. -/
theorem integrable_euclideanSpace_iff_integrable_unitSphere_prod (hm : 0 < m) {g : E → V} :
    Integrable g ↔ Integrable (fun p : unitSphere m × Ioi (0 : ℝ) => g (p.2.1 • (p.1 : E)))
      ((sphereMeasure m).prod (Measure.volumeIoiPow (m - 1))) := by
  rw [← measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_emb
      (euclideanSpaceEquiv m).symm.toHomeomorph.measurableEmbedding,
    integrable_iff_integrable_unitSphere_prod hm]
  simp only [Function.comp_apply, map_smul, ContinuousLinearEquiv.symm_apply_apply]

end Polar

/-! ## The Legendre polynomial `P_{k,m}` -/

/-- **[BDeSS10b, p. 8]**: `P_{k,m}(t) = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}(t)`, `m ≥ 3`. -/
theorem legendreSpace_eval (hm : 3 ≤ m) (k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval t = ((k.factorial * (m - 3).factorial : ℕ) : ℝ) /
      ((k + m - 3).factorial : ℝ) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t := by
  simp only [legendreSpace, show m ≠ 2 by omega, ↓reduceIte]
  rw [eval_mul, eval_C, gegenbauerPolynomial_eval_one,
    show 2 * (((m : ℝ) - 2) / 2) = ((m - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 2 ≤ m)]; push_cast; ring,
    ascPochhammer_nat_eq_natCast_ascFactorial]
  have hA : ((m - 3).factorial : ℝ) * ((m - 2).ascFactorial k : ℝ) =
      ((k + m - 3).factorial : ℝ) := by
    have := Nat.factorial_mul_ascFactorial' (m - 2) k (by omega)
    rw [show m - 2 + k - 1 = k + m - 3 by omega, show m - 2 - 1 = m - 3 by omega] at this
    exact_mod_cast this
  rw [← hA]
  have h1 : ((m - 3).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((m - 2).ascFactorial k : ℝ) ≠ 0 := by
    rw [show m - 2 = m - 3 + 1 by omega]
    exact Nat.cast_ne_zero.2 (Nat.ascFactorial_pos _ _).ne'
  push_cast
  field_simp

/-- `P_{k,m}` has the parity of `k`: `P_{k,m}(−t) = (−1)ᵏ P_{k,m}(t)`. -/
theorem legendreSpace_eval_neg (m k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval (-t) = (-1) ^ k * (legendreSpace m k).eval t := by
  unfold legendreSpace
  split_ifs
  · rw [Polynomial.Chebyshev.T_eval_neg, Int.cast_negOnePow_natCast]
  · simp only [eval_mul, eval_C, gegenbauerPolynomial_eval_neg]
    ring

/-- **The Funk–Hecke coefficient in the variable of Theorem 1**, `m ≥ 2`:
`λ_k(f) = A_{m−1} ∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2} P_{k,m}(t) dt` for `f` continuous on
`[−1, 1]`. -/
theorem funkHeckeCoefficient_eq_legendreSpace (hm : 2 ≤ m) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (k : ℕ) :
    funkHeckeCoefficient m k f = 2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
      ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t := by
  rcases hm.eq_or_lt with rfl | hm3
  · rw [funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn hf,
      show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num,
      show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2) by norm_num, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow, mul_div_assoc, div_self (Real.sqrt_ne_zero'.2 pi_pos), mul_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [legendreSpace, ↓reduceIte]
    ring
  · have hc : (sphereMeasure (m - 1)).real univ =
        2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) := by
      rw [sphereMeasure_real_univ_eq_two_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul pi_pos.le, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      ring_nf
    rw [funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn hm3 hf, hc]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [legendreSpace, show m ≠ 2 by omega, ↓reduceIte, eval_mul, eval_C]
    ring

/-- **Theorem 1 [Funk–Hecke theorem in space]**: for `S_k = p|_{S^{m−1}}`, `p` a homogeneous
harmonic polynomial of degree `k`, `g` with `r^{m−1} g(r)` integrable on `(0, ∞)`, `f` continuous on
`[−1, 1]` and `η ∈ S^{m−1}`, `m ≥ 2`:
`∫ g(|x|) f(⟨x/|x|, η⟩) S_k(x/|x|) dx =
A_{m−1} (∫₀^∞ g(r) r^{m−1} dr) (∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2} P_{k,m}(t) dt) S_k(η)`.
The integrability hypothesis of the paper is kept but not needed: the proof is an identity of
Bochner integrals, both sides vanishing together when the integrand is not integrable. -/
theorem integral_funkHecke_space (hm : 2 ≤ m) {g : ℝ → ℝ}
    (_hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) {η : E} (hη : ‖η‖ = 1) :
    ∫ x : E, g ‖x‖ * f (⟪x, η⟫ / ‖x‖) * (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) =
      2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        (∫ r in Ioi (0 : ℝ), g r * r ^ (m - 1)) *
        (∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (legendreSpace m k).eval t) * MvPolynomial.eval (WithLp.ofLp η) p := by
  have hm0 : 0 < m := by omega
  have hpk := ((mem_scalarHarmonicSubmodule p).1 hp).1
  rw [integral_euclideanSpace_eq_integral_unitSphere_prod hm0]
  have hpt : ∀ q : unitSphere m × Ioi (0 : ℝ),
      g ‖q.2.1 • (q.1 : E)‖ * f (⟪q.2.1 • (q.1 : E), η⟫ / ‖q.2.1 • (q.1 : E)‖) *
        (MvPolynomial.eval (WithLp.ofLp (q.2.1 • (q.1 : E))) p / ‖q.2.1 • (q.1 : E)‖ ^ k) =
      f ⟪(q.1 : E), η⟫ * MvPolynomial.eval (WithLp.ofLp (q.1 : E)) p * g q.2.1 := by
    rintro ⟨ω, r, hr⟩
    have hr0 : (0 : ℝ) < r := hr
    have hω : ‖(ω : E)‖ = 1 := mem_unitSphere_iff.1 ω.2
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hω, mul_one, real_inner_smul_left,
      WithLp.ofLp_smul, mvPolynomial_eval_smul_of_isHomogeneous hpk]
    rw [mul_div_cancel_left₀ _ hr0.ne', mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
    ring
  simp only [hpt]
  rw [integral_prod_mul (fun ω : unitSphere m => f ⟪(ω : E), η⟫ *
      MvPolynomial.eval (WithLp.ofLp (ω : E)) p) (fun r : Ioi (0 : ℝ) => g r),
    integral_volumeIoiPow (m - 1) g]
  have hFH := integral_comp_inner_mul_sphericalHarmonic_of_continuousOn hf
    (Submodule.mem_map_of_mem (f := scalarSphereRestrict m) hp) ⟨η, mem_unitSphere_iff.2 hη⟩
  change ∫ ω, f ⟪(ω : E), η⟫ * MvPolynomial.eval (WithLp.ofLp (ω : E)) p ∂sphereMeasure m =
    funkHeckeCoefficient m k f * MvPolynomial.eval (WithLp.ofLp η) p at hFH
  rw [hFH, funkHeckeCoefficient_eq_legendreSpace hm hf]
  simp only [smul_eq_mul, mul_comm (_ ^ (m - 1))]
  ring

/-- **Corollary 1**: the integral of Theorem 1 vanishes when `f` is odd and `k` even, or `f` even
and `k` odd. -/
theorem integral_funkHecke_space_eq_zero (hm : 2 ≤ m) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) {η : E} (hη : ‖η‖ = 1)
    (hpar : ((∀ t, f (-t) = -f t) ∧ Even k) ∨ ((∀ t, f (-t) = f t) ∧ Odd k)) :
    ∫ x : E, g ‖x‖ * f (⟪x, η⟫ / ‖x‖) * (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) = 0 := by
  rw [integral_funkHecke_space hm hg hf hp hη]
  set h : ℝ → ℝ := fun t => f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t
  have hodd : ∀ t, h (-t) = -h t := by
    intro t
    simp only [h, legendreSpace_eval_neg, neg_sq]
    rcases hpar with ⟨hf', hk⟩ | ⟨hf', hk⟩
    · rw [hf', hk.neg_one_pow]
      ring
    · rw [hf', hk.neg_one_pow]
      ring
  have h0 : ∫ t in (-1 : ℝ)..1, h t = 0 := by
    have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) h
    simp only [hodd, intervalIntegral.integral_neg, neg_neg] at this
    linarith
  change _ * (∫ t in (-1 : ℝ)..1, h t) * _ = 0
  rw [h0, mul_zero, zero_mul]

/-! ## Clifford-valued profiles -/

/-- The `ℂ_m` coordinates of a realized Clifford polynomial are the evaluations of its coordinate
polynomials: `P(y) = ∑_A p_A(y) e_A`. -/
theorem cliffordC_cliffordPolynomialRealize_eq_sum (P : CliffordPolynomial m)
    (y : EuclideanPoint m) :
    cliffordC m (cliffordPolynomialRealize m P y) =
      ∑ A, MvPolynomial.eval y (cliffordPolynomialCoordinate m P A) •
        cliffordC m (euclideanCliffordBasis m A) := by
  conv_lhs => rw [eq_sum_cliffordC_basis (cliffordC m (cliffordPolynomialRealize m P y))]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [cliffordC_apply, euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize,
    Complex.coe_smul]

/-- **The Funk–Hecke formula on the sphere, Clifford-valued**: for `P` a Clifford polynomial,
homogeneous of degree `j` and harmonic, and `G` continuous on `[−1, 1]`,
`∫_{S^{m−1}} G(⟨ω, η⟩) P(ω) dσ(ω) = λ_j(G) P(η)`, coordinatewise from
`integral_comp_inner_mul_sphericalHarmonic_of_continuousOn`. -/
theorem integral_comp_inner_smul_cliffordC_realize {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc (-1) 1)) {j : ℕ} {P : CliffordPolynomial m}
    (hPh : P ∈ homogeneousCliffordSubmodule m j) (hPΔ : PolynomialHarmonic P)
    (η : unitSphere m) :
    ∫ ω, G ⟪(ω : E), η⟫ • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ω : E)))
        ∂sphereMeasure m =
      funkHeckeCoefficient m j G •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (η : E))) := by
  have hGc : Continuous fun ω : unitSphere m => G ⟪(ω : E), η⟫ :=
    hG.comp_continuous (continuous_subtype_val.inner continuous_const)
      fun ω => inner_unitSphere_mem_Icc ω η
  simp only [cliffordC_cliffordPolynomialRealize_eq_sum, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ fun A _ => integrable_sphereMeasure_of_continuous
    (φ := fun ω : unitSphere m => (G ⟪(ω : E), η⟫ * MvPolynomial.eval (WithLp.ofLp (ω : E))
      (cliffordPolynomialCoordinate m P A)) • cliffordC m (euclideanCliffordBasis m A))
    ((hGc.mul ((MvPolynomial.continuous_eval _).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))).smul continuous_const)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integral_smul_const]
  have hmem : cliffordPolynomialCoordinate m P A ∈ scalarHarmonicSubmodule m j :=
    (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hPh A,
      hPΔ.scalarHarmonic_cliffordPolynomialCoordinate A⟩
  have hFH := integral_comp_inner_mul_sphericalHarmonic_of_continuousOn hG
    (Submodule.mem_map_of_mem (f := scalarSphereRestrict m) hmem) η
  change ∫ ω, G ⟪(ω : E), η⟫ * MvPolynomial.eval (WithLp.ofLp (ω : E))
      (cliffordPolynomialCoordinate m P A) ∂sphereMeasure m =
    funkHeckeCoefficient m j G * MvPolynomial.eval (WithLp.ofLp (η : E))
      (cliffordPolynomialCoordinate m P A) at hFH
  rw [hFH]

/-- **The Funk–Hecke theorem in space for a profile, Clifford-valued**: for `P` a Clifford
polynomial, homogeneous of degree `j` and harmonic, `F(r, t)` continuous in `t ∈ [−1, 1]` for every
`r > 0`, with `x ↦ F(|x|, ⟨x, η⟩/|x|) P(x)` integrable, and `η ∈ S^{m−1}`, `m ≥ 1`:
`∫ F(|x|, ⟨x, η⟩/|x|) P(x) dx = (∫₀^∞ r^{m−1+j} λ_j(F(r, ·)) dr) P(η)`. -/
theorem integral_profile_smul_realize (hm : 0 < m) {j : ℕ} {P : CliffordPolynomial m}
    (hPh : P ∈ homogeneousCliffordSubmodule m j) (hPΔ : PolynomialHarmonic P)
    {F : ℝ → ℝ → ℝ} (hF : ∀ r, 0 < r → ContinuousOn (F r) (Icc (-1) 1)) {η : E} (hη : ‖η‖ = 1)
    (hint : Integrable (fun x : E => F ‖x‖ (⟪x, η⟫ / ‖x‖) •
      cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)))) :
    ∫ x : E, F ‖x‖ (⟪x, η⟫ / ‖x‖) • cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) =
      (∫ r in Ioi (0 : ℝ), r ^ (m - 1 + j) * funkHeckeCoefficient m j (F r)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
  have hpt : ∀ q : unitSphere m × Ioi (0 : ℝ),
      F ‖q.2.1 • (q.1 : E)‖ (⟪q.2.1 • (q.1 : E), η⟫ / ‖q.2.1 • (q.1 : E)‖) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (q.2.1 • (q.1 : E)))) =
      (q.2.1 ^ j * F q.2.1 ⟪(q.1 : E), η⟫) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (q.1 : E))) := by
    rintro ⟨ω, r, hr⟩
    have hr0 : (0 : ℝ) < r := hr
    have hω : ‖(ω : E)‖ = 1 := mem_unitSphere_iff.1 ω.2
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hω, mul_one, real_inner_smul_left,
      WithLp.ofLp_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous hPh, map_smul,
      smul_smul]
    rw [mul_div_cancel_left₀ _ hr0.ne', mul_comm]
  have hint' := (integrable_euclideanSpace_iff_integrable_unitSphere_prod hm).1 hint
  simp only [hpt] at hint'
  rw [integral_euclideanSpace_eq_integral_unitSphere_prod hm]
  simp only [hpt]
  rw [integral_prod_symm _ hint']
  have hinner : ∀ r : Ioi (0 : ℝ),
      ∫ ω, (r.1 ^ j * F r.1 ⟪(ω : E), η⟫) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (ω : E))) ∂sphereMeasure m =
        (r.1 ^ j * funkHeckeCoefficient m j (F r.1)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) := by
    rintro ⟨r, hr⟩
    simp only [mul_smul]
    rw [integral_smul, integral_comp_inner_smul_cliffordC_realize (hF r hr) hPh hPΔ
      ⟨η, mem_unitSphere_iff.2 hη⟩]
  simp only [hinner]
  rw [integral_smul_const, integral_volumeIoiPow (m - 1)
    fun r => r ^ j * funkHeckeCoefficient m j (F r)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [smul_eq_mul, pow_add]
  ring

end CliffordAnalysis
