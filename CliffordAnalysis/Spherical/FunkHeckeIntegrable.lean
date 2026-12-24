/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.FunkHeckeContinuous

/-!
# The Funk–Hecke formula for integrable `F`

`Spherical/FunkHeckeContinuous.lean` proves the Funk–Hecke formula for `F` continuous on
`[−1, 1]`.  Here the hypothesis is that of [PS15, Theorem 3]: only
`∫_{−1}^{1} |F(t)| (1 − t²)^{(n−3)/2} dt < ∞`.

## Main results

* `integral_comp_inner_mul_sphericalHarmonic_of_integrableOn` — **the Funk–Hecke formula for
  integrable `F`** [PS15, Theorem 3], `n ≥ 3`, `μ = (n − 2)/2`: if `F(t) (1 − t²)^{(n−3)/2}` is
  integrable on `(−1, 1)` and `Y ∈ H_k`, then `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) =
  Y(η) σ(S^{n−2}) C_k^μ(1)⁻¹ ∫_{−1}^{1} F(t) C_k^μ(t) (1 − t²)^{(n−3)/2} dt`.
* `funkHeckeCoefficient_eq_intervalIntegral_of_integrableOn`,
  `integral_comp_inner_mul_sphericalHarmonic_eq_funkHeckeCoefficient_of_integrableOn` — the same
  with the Funk–Hecke constant `λ_k(F)`, whose one-variable form holds for every such `F`.
* `integral_comp_inner_mul_sphericalHarmonic_eq_gegenbauer_of_integrable` — the Gegenbauer form
  `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = (∫ F(⟨ζ, η⟩) C_k^μ(⟨ζ, η⟩) dσ(ζ)) / C_k^μ(1) · Y(η)` for every `F`
  integrable for the image of `σ` under `ω ↦ ⟨ω, η⟩`.

## The route

With `h(ω) = Y(ω) − C_k^μ(⟨ω, η⟩)/C_k^μ(1) · Y(η)` (continuous, bounded), the continuous case
says `∫ f(⟨ω, η⟩) h(ω) dσ(ω) = 0` for bounded continuous `f`.  So the images of `h⁺ σ` and
`h⁻ σ` under `ω ↦ ⟨ω, η⟩`, finite measures on `ℝ`, agree on bounded continuous functions, hence
are equal (`ext_of_forall_integral_eq_of_IsFiniteMeasure`), and `∫ F(⟨ω, η⟩) h(ω) dσ(ω) = 0` for
every `F` integrable for the image of `σ`: no density argument in `L¹`.  The pushforward
`map_inner_eq_withDensity` turns the hypothesis on `F` into integrability for the image of `σ`,
and the right-hand side into the one-variable integral.

## Hypotheses

`n ≥ 3`: for `n = 2` the formula of [PS15] divides by `C_k^0(1) = 0` when `k ≥ 1`.  The
hypothesis on `F` is `IntegrableOn (fun t => F t * (1 − t²)^{(n−3)/2}) (Ioo (−1) 1)`: the finite
integral of `|F(t)| (1 − t²)^{(n−3)/2}` of [PS15], with the (a.e. strong) measurability of `F` that
this integral presupposes.  No continuity of `F` is assumed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- If `∫ f(φ x) h(x) dσ(x) = 0` for every bounded continuous `f`, with `h` bounded and
measurable, then `∫ G(φ x) h(x) dσ(x) = 0` for every `G` integrable for the image of `σ`: the
images of `h⁺ σ` and `h⁻ σ` agree. -/
private theorem integral_comp_mul_eq_zero {X : Type*} [MeasurableSpace X] {σ : Measure X}
    [IsFiniteMeasure σ] {φ : X → ℝ} (hφ : Measurable φ) {h : X → ℝ} (hhm : Measurable h)
    {K : ℝ} (hK : ∀ x, |h x| ≤ K)
    (h0 : ∀ f : BoundedContinuousFunction ℝ ℝ, ∫ x, f (φ x) * h x ∂σ = 0)
    {G : ℝ → ℝ} (hG : Integrable G (σ.map φ)) :
    ∫ x, G (φ x) * h x ∂σ = 0 := by
  have hp : Measurable fun x => ENNReal.ofReal (h x) := ENNReal.measurable_ofReal.comp hhm
  have hm : Measurable fun x => ENNReal.ofReal (-h x) :=
    ENNReal.measurable_ofReal.comp hhm.neg
  have hpb : ∀ x, ‖max (h x) 0‖ ≤ K := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (hK x)) ((abs_nonneg _).trans (hK x))
  have hmb : ∀ x, ‖max (-h x) 0‖ ≤ K := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hK x)) ((abs_nonneg _).trans (hK x))
  have hpm : AEStronglyMeasurable (fun x => max (h x) 0) σ :=
    (hhm.max measurable_const).aestronglyMeasurable
  have hmm : AEStronglyMeasurable (fun x => max (-h x) 0) σ :=
    (hhm.neg.max measurable_const).aestronglyMeasurable
  have hi : Integrable h σ :=
    .of_bound hhm.aestronglyMeasurable K (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)
  have : IsFiniteMeasure (σ.withDensity fun x => ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  have : IsFiniteMeasure (σ.withDensity fun x => ENNReal.ofReal (-h x)) :=
    isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hlt : ∀ r : X → ℝ, ∀ᵐ x ∂σ, ENNReal.ofReal (r x) < ⊤ := fun r =>
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have hsplit : ∀ u : ℝ → ℝ, ∀ x, u (φ x) * h x =
      max (h x) 0 * u (φ x) - max (-h x) 0 * u (φ x) := fun u x => by
    rcases le_total 0 (h x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.2 hx)]; ring
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.2 hx)]; ring
  have hmap : (σ.withDensity fun x => ENNReal.ofReal (h x)).map φ =
      (σ.withDensity fun x => ENNReal.ofReal (-h x)).map φ := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have hfm : AEStronglyMeasurable (fun x => f (φ x)) σ :=
      (f.continuous.measurable.comp hφ).aestronglyMeasurable
    have hfb : ∀ᵐ x ∂σ, ‖f (φ x)‖ ≤ ‖f‖ := .of_forall fun x => f.norm_coe_le_norm _
    rw [integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hp (hlt h),
      integral_withDensity_eq_integral_toReal_smul hm (hlt fun x => -h x)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
    rw [← sub_eq_zero, ← integral_sub ((Integrable.of_bound hpm K (.of_forall hpb)).mul_bdd hfm hfb)
        ((Integrable.of_bound hmm K (.of_forall hmb)).mul_bdd hfm hfb)]
    exact (integral_congr_ae (.of_forall fun x => (hsplit f x).symm)).trans (h0 f)
  have hGi : Integrable (fun x => G (φ x)) σ :=
    (integrable_map_measure hG.1 hφ.aemeasurable).1 hG
  have e : ∀ r : X → ℝ, Measurable r →
      ∫ y, G y ∂((σ.withDensity fun x => ENNReal.ofReal (r x)).map φ) =
        ∫ x, max (r x) 0 * G (φ x) ∂σ := fun r hr => by
    rw [integral_map hφ.aemeasurable
        (hG.1.mono_ac ((withDensity_absolutelyContinuous σ _).map hφ)),
      integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal (hlt r)]
    rfl
  rw [integral_congr_ae (.of_forall (hsplit G)),
    integral_sub (hGi.bdd_mul hpm (.of_forall hpb)) (hGi.bdd_mul hmm (.of_forall hmb)),
    ← e h hhm, ← e (fun x => -h x) hhm.neg, hmap, sub_self]

/-- A function integrable on the sphere times a continuous one is integrable. -/
private theorem integrable_mul_of_continuous {g u : unitSphere n → ℝ}
    (hg : Integrable g (sphereMeasure n)) (hu : Continuous u) :
    Integrable (fun ω => g ω * u ω) (sphereMeasure n) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  exact hg.mul_bdd hu.aestronglyMeasurable (.of_forall fun x => hK x (mem_univ x))

/-- The continuous case: `∫ f(⟨ω, η⟩) (Y(ω) − C_k^μ(⟨ω, η⟩)/C_k^μ(1) · Y(η)) dσ(ω) = 0`. -/
private theorem integral_comp_inner_mul_sub_eq_zero (hn : 3 ≤ n) {k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n k) (η : unitSphere n) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ ω, f (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) *
        (Y ω - (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * Y η) ∂sphereMeasure n = 0 := by
  have hφ : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hfi : Integrable (fun ω : unitSphere n => f (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n) := integrable_sphereMeasure_of_continuous (hf.comp hφ)
  simp_rw [mul_sub]
  rw [integral_sub (integrable_mul_of_continuous hfi (continuous_of_mem_sphericalHarmonicSubmodule
      hY)) (integrable_mul_of_continuous hfi
        (u := fun ω => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) /
            (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * Y η)
        ((((Polynomial.continuous _).comp hφ).div_const _).mul continuous_const)),
    integral_comp_inner_mul_sphericalHarmonic_eq_gegenbauer hn hf hY η, sub_eq_zero]
  simp_rw [← mul_assoc, mul_div_assoc']
  rw [integral_mul_const, integral_div]

/-- **The Funk–Hecke formula in Gegenbauer form for integrable `F`**, `n ≥ 3`: for `F`
integrable for the image of `σ` under `ω ↦ ⟨ω, η⟩` and `Y ∈ H_k`,
`∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = (∫ F(⟨ζ, η⟩) C_k^μ(⟨ζ, η⟩) dσ(ζ)) / C_k^μ(1) · Y(η)`. -/
theorem integral_comp_inner_mul_sphericalHarmonic_eq_gegenbauer_of_integrable (hn : 3 ≤ n)
    {k : ℕ} {Y : unitSphere n → ℝ} (hY : Y ∈ sphericalHarmonicSubmodule n k) (η : unitSphere n)
    {F : ℝ → ℝ} (hF : Integrable F
      ((sphereMeasure n).map fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
      (∫ ζ, F (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) *
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n) /
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * Y η := by
  have hφ : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hC : Continuous fun ω : unitSphere n => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
      (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := (Polynomial.continuous _).comp hφ
  have hh := (continuous_of_mem_sphericalHarmonicSubmodule hY).sub
    ((hC.div_const ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1)).mul
      (continuous_const (y := Y η)))
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have h0 : ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) *
        (Y ω - (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * Y η) ∂sphereMeasure n = 0 :=
    integral_comp_mul_eq_zero hφ.measurable hh.measurable (K := K)
      (fun x => by simpa only [Real.norm_eq_abs] using hK x (mem_univ x))
      (fun f => integral_comp_inner_mul_sub_eq_zero hn hY η f.continuous) hF
  have hFi : Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n) := (integrable_map_measure hF.1 hφ.aemeasurable).1 hF
  simp_rw [mul_sub] at h0
  rw [integral_sub (integrable_mul_of_continuous hFi (continuous_of_mem_sphericalHarmonicSubmodule
      hY)) (integrable_mul_of_continuous hFi
        (u := fun ω => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) /
            (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * Y η)
        ((hC.div_const _).mul continuous_const)),
    sub_eq_zero] at h0
  rw [h0]
  simp_rw [← mul_assoc, mul_div_assoc']
  rw [integral_mul_const, integral_div]

/-- The hypothesis of [PS15, Theorem 3] makes `F` a.e. strongly measurable on `[−1, 1]`:
`F = (F w) w⁻¹` on `(−1, 1)`, where the weight `w(t) = (1 − t²)^{(n−3)/2}` is positive. -/
private theorem aestronglyMeasurable_of_integrableOn {F : ℝ → ℝ}
    (hF : IntegrableOn (fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1) 1)) :
    AEStronglyMeasurable F (volume.restrict (Icc (-1 : ℝ) 1)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine (hF.1.mul (by fun_prop : Measurable fun t : ℝ =>
    ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))⁻¹).aestronglyMeasurable).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  have hw : 0 < (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _
  exact mul_inv_cancel_right₀ hw.ne' _

/-- The hypothesis of [PS15, Theorem 3] is integrability of `F` for the image of `σ` under
`ω ↦ ⟨ω, η⟩`, `n ≥ 2`. -/
private theorem integrable_map_inner_of_integrableOn (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hF : IntegrableOn (fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1) 1))
    (η : unitSphere n) :
    Integrable F
      ((sphereMeasure n).map fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := by
  rw [map_inner_eq_withDensity hn η, integrable_withDensity_iff_integrable_smul'
      (Measurable.ennreal_ofReal (by fun_prop))
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine (hF.const_mul ((sphereMeasure (n - 1)).real univ)).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  have hw : 0 < (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _
  simp only
  rw [ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg hw.le), smul_eq_mul]
  ring

/-- **The Funk–Hecke formula for integrable `F`** [PS15, Theorem 3], `n ≥ 3`, `μ = (n − 2)/2`:
if `∫_{−1}^{1} |F(t)| (1 − t²)^{(n−3)/2} dt < ∞` (with `F` measurable), `Y ∈ H_k` and
`η ∈ S^{n−1}`, then `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) =
Y(η) σ(S^{n−2}) C_k^μ(1)⁻¹ ∫_{−1}^{1} F(t) C_k^μ(t) (1 − t²)^{(n−3)/2} dt`. -/
theorem integral_comp_inner_mul_sphericalHarmonic_of_integrableOn (hn : 3 ≤ n) {F : ℝ → ℝ}
    (hF : IntegrableOn (fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1) 1))
    {k : ℕ} {Y : unitSphere n → ℝ} (hY : Y ∈ sphericalHarmonicSubmodule n k)
    (η : unitSphere n) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
      Y η * (sphereMeasure (n - 1)).real univ *
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1)⁻¹ *
          ∫ t in (-1 : ℝ)..1, F t * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rw [integral_comp_inner_mul_sphericalHarmonic_eq_gegenbauer_of_integrable hn hY η
      (integrable_map_inner_of_integrableOn (by omega) hF η),
    integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable (by omega)
      (G := fun t => F t * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t)
      ((aestronglyMeasurable_of_integrableOn hF).mul
        (Polynomial.continuous _).aestronglyMeasurable) η]
  ring

/-- **The one-variable Funk–Hecke constant for integrable `F`**, `n ≥ 3`, `μ = (n − 2)/2`: under
the hypothesis of [PS15, Theorem 3],
`λ_k(F) = σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt`. -/
theorem funkHeckeCoefficient_eq_intervalIntegral_of_integrableOn (hn : 3 ≤ n) {F : ℝ → ℝ}
    (hF : IntegrableOn (fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1) 1))
    (k : ℕ) :
    funkHeckeCoefficient n k F =
      (sphereMeasure (n - 1)).real univ *
        ∫ t in (-1 : ℝ)..1, F t * ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (by omega : 0 < n)
  rw [funkHeckeCoefficient_eq_integral_gegenbauerPolynomial hn k ⟨u, hu⟩,
    integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable (by omega)
      (G := fun t => F t * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t)
      ((aestronglyMeasurable_of_integrableOn hF).mul
        (Polynomial.continuous _).aestronglyMeasurable) ⟨u, hu⟩,
    mul_div_assoc, ← intervalIntegral.integral_div]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- **The Funk–Hecke formula for integrable `F` with the Funk–Hecke constant**, `n ≥ 3`: under
the hypothesis of [PS15, Theorem 3], `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)` for `Y ∈ H_k`. -/
theorem integral_comp_inner_mul_sphericalHarmonic_eq_funkHeckeCoefficient_of_integrableOn
    (hn : 3 ≤ n) {F : ℝ → ℝ}
    (hF : IntegrableOn (fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1) 1))
    {k : ℕ} {Y : unitSphere n → ℝ} (hY : Y ∈ sphericalHarmonicSubmodule n k)
    (η : unitSphere n) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
      funkHeckeCoefficient n k F * Y η := by
  rw [integral_comp_inner_mul_sphericalHarmonic_eq_gegenbauer_of_integrable hn hY η
      (integrable_map_inner_of_integrableOn (by omega) hF η),
    funkHeckeCoefficient_eq_integral_gegenbauerPolynomial hn k η]

end CliffordAnalysis
