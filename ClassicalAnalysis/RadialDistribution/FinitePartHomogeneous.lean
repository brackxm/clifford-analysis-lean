/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.FinitePartHadamard
public import ClassicalAnalysis.Sphere.BallDivergence
public import ClassicalAnalysis.NormalizedRadial.Fourier
public import ClassicalAnalysis.Calculus.ParametricSmooth

/-!
# The finite part of a homogeneous distribution in odd dimension

[BDKS05, §5]: on `ℝᵈ` a weight `h`, smooth off `0` and homogeneous of degree `−q`, is regularized by
`⟨Fp r₊^{d−1−q}, ∫_{S^{d−1}} h(ω) χ(rω) dσ(ω)⟩`, the radial finite part of its angular part. When `h`
has the parity `(−1)^q` and `d` is odd, the radial function `Φ(r) = ∫ h(ω) χ(rω) dσ` has the parity
`(−1)^q`, its Taylor coefficient of order `q − d` vanishes, and no logarithmic term appears: this is
the absence of genuine poles of [BDKS05, Theorem 5.1]. The finite part then commutes with
derivatives: `Fp[∂_e h] = −Fp[h] ∘ ∂_e`, and the derivatives `∂_e^j(⟨x, m⟩/|x|²)` are their own finite
parts, every `j`.

* `sphereWeightIntegral`, `homogeneousFinitePart` — `Φ_h[χ](r) = ∫_{S^{d−1}} h(ω) χ(rω) dσ(ω)` and
  `⟨Fp r₊^{d−1−q}, Φ_h[χ]⟩` (`finitePartE`, the Taylor polynomial of degree `< q − d` subtracted),
  `homogeneousFinitePart_congr`, `homogeneousFinitePart_const_mul` — it sees `h` on the sphere only, and
  is linear in `h`;
  `contDiff_sphereWeightIntegral`, `sphereWeightIntegral_neg`, `exists_norm_sphereWeightIntegral_le`,
  `integrableOn_rpow_smul_sphereWeightIntegral` — `Φ_h[χ]` is smooth, of the parity of `h`, and
  rapidly decreasing for Schwartz `χ`;
* `homogeneousFinitePart_eq_integral` — **for `q < d` the finite part is the function**:
  `⟨Fp r₊^{d−1−q}, Φ_h[χ]⟩ = ∫ h χ`, by polar coordinates;
* `homogeneousFinitePart_fderiv` — **the derivative rule**, `d` odd: for `h` of degree `−q` and parity
  `(−1)^q`, `⟨Fp, Φ_{∂_e h}[χ]⟩ = −⟨Fp, Φ_h[∂_e χ]⟩`. The proof is the `ε`-boundary computation:
  the flux `r^{d−1} ∫ h(rω)χ(rω)⟨ω, e⟩ dσ` has derivative `r^{d−1} ∫ ∂_e(hχ)(rω) dσ`
  (`hasDerivAt_sphereFlux`, the divergence theorem in differential form), so
  `∫_ε^∞ r^{d−1−q} Φ_h[∂_e χ] + ∫_ε^∞ r^{d−2−q} Φ_{∂_e h}[χ] = −ε^{d−1−q} Φ_{⟨·, e⟩h}[χ](ε)`; both
  integrals have the finite parts as Hadamard limits, the boundary term has Hadamard limit `0` by
  parity, and Hadamard limits are unique (`ClassicalAnalysis/DistributionTheory/FinitePartHadamard.lean`);
* `innerNormSqInvDeriv_neg`, `innerNormSqInvDeriv_map` — `∂_e^j(⟨x, m⟩/|x|²)` has the parity
  `(−1)^{j+1}` and commutes with linear isometries;
* `homogeneousFinitePart_innerNormSqInvDeriv`, `homogeneousFinitePart_innerNormSqInvDeriv_comp` —
  **for `d` odd the distributional derivative `(−1)^j ∫ ⟨x, m⟩/|x|² ∂_e^j χ` is the finite part of
  `∂_e^j(⟨x, m⟩/|x|²)`**, every `j`, on `ℝᵈ` and, through a linear isometry onto `ℝᵈ`, on every
  `d`-dimensional inner product space.

The sphere is the round sphere of `EuclideanSpace ℝ (Fin d)` with mathlib's surface measure
(`sphereMeasure`); test functions are Schwartz functions, not only compactly supported ones.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Topology Metric
open scoped ContDiff SchwartzMap InnerProductSpace

namespace ClassicalAnalysis

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-! ## Sphere integrals against a weight -/

/-- `Φ_h[χ](r) = ∫_{S^{d−1}} h(ω) χ(rω) dσ(ω)`. -/
def sphereWeightIntegral (h χ : EuclideanSpace ℝ (Fin d) → ℂ) (r : ℝ) : ℂ :=
  ∫ w, h w * χ (r • (w : EuclideanSpace ℝ (Fin d))) ∂sphereMeasure d

/-- **The radial finite part** `⟨Fp r₊^{d−1−q}, ∫_{S^{d−1}} h(ω) χ(rω) dσ(ω)⟩` of a weight `h` of
degree `−q` [BDKS05, §5]: the Taylor polynomial of degree `< q − d` subtracted, none for `q ≤ d`. -/
def homogeneousFinitePart (q : ℕ) (h χ : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  finitePartE (q - d) ((d : ℝ) - 1 - q) (sphereWeightIntegral h χ)

theorem coe_unitSphere_ne_zero (w : unitSphere d) : (w : 𝔼) ≠ 0 := fun h0 => by
  have := norm_coe_unitSphere w
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem sphere_subset_compl_zero : Metric.sphere (0 : 𝔼) 1 ⊆ {0}ᶜ := fun y hy h0 => by
  rw [mem_singleton_iff] at h0
  rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hy
  exact zero_ne_one hy

/-- The finite part sees `h` on the sphere only. -/
theorem homogeneousFinitePart_congr {q : ℕ} {h₁ h₂ : 𝔼 → ℂ} (hh : ∀ y : 𝔼, y ≠ 0 → h₁ y = h₂ y)
    (χ : 𝔼 → ℂ) : homogeneousFinitePart q h₁ χ = homogeneousFinitePart q h₂ χ := by
  have : sphereWeightIntegral h₁ χ = sphereWeightIntegral h₂ χ := funext fun r => by
    unfold sphereWeightIntegral
    exact integral_congr_ae (Eventually.of_forall fun w => by
      simp only [hh _ (coe_unitSphere_ne_zero w)])
  rw [homogeneousFinitePart, homogeneousFinitePart, this]

/-- The finite part is `ℂ`-linear in the weight. -/
theorem homogeneousFinitePart_const_mul (q : ℕ) (c : ℂ) (h χ : 𝔼 → ℂ) :
    homogeneousFinitePart q (fun y => c * h y) χ = c * homogeneousFinitePart q h χ := by
  have : sphereWeightIntegral (fun y => c * h y) χ = fun r => c * sphereWeightIntegral h χ r :=
    funext fun r => by
      unfold sphereWeightIntegral
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun w => by dsimp only; ring)
  rw [homogeneousFinitePart, homogeneousFinitePart, this, finitePartE_const_mul]

/-- `Φ_h[χ]` is `C^∞` for `h` smooth off `0` and `χ` smooth, by differentiation under the integral. -/
theorem contDiff_sphereWeightIntegral {h χ : 𝔼 → ℂ} (hh : ContDiffOn ℝ ∞ h {0}ᶜ)
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (sphereWeightIntegral h χ) := by
  set k : Set 𝔼 := Metric.sphere 0 1
  have hk : IsCompact k := isCompact_sphere 0 1
  have hf : ContDiffOn ℝ ∞ (Function.uncurry fun (r : ℝ) (y : 𝔼) => h y * χ (r • y))
      (univ ×ˢ k) := by
    have : ContDiffOn ℝ ∞ (fun p : ℝ × 𝔼 => h p.2 * χ (p.1 • p.2))
        (univ ×ˢ ({0}ᶜ : Set 𝔼)) :=
      (hh.comp contDiffOn_snd fun p (hp : p ∈ (univ : Set ℝ) ×ˢ ({0}ᶜ : Set 𝔼)) => hp.2).mul
        (hχ.comp (contDiff_fst.smul contDiff_snd)).contDiffOn
    exact this.mono (prod_mono subset_rfl sphere_subset_compl_zero)
  have h1 := hf.parametric_integral (μ := (sphereMeasure d).map Subtype.val) isOpen_univ hk
    subset_rfl (measure_ne_top _ _)
  rw [contDiffOn_univ] at h1
  convert h1 using 1
  funext r
  have hG : ContinuousOn (fun y : 𝔼 => h y * χ (r • y)) (Set.range (Subtype.val : unitSphere d → 𝔼)) := by
    rw [Subtype.range_coe]
    exact (hh.continuousOn.mono sphere_subset_compl_zero).mul
      (hχ.continuous.comp (continuous_const_smul r)).continuousOn
  have := integral_eq_setIntegral_map (μ := sphereMeasure d)
    (g := (Subtype.val : unitSphere d → 𝔼)) continuous_subtype_val hG
  rw [Subtype.range_coe] at this
  show ∫ w, h w * χ (r • (w : 𝔼)) ∂sphereMeasure d = _
  exact this

/-- **Parity**: if `h(−y) = (−1)^p h(y)`, then `Φ_h[χ](−r) = (−1)^p Φ_h[χ](r)`, the surface measure being
invariant under `ω ↦ −ω`. -/
theorem sphereWeightIntegral_neg {h : 𝔼 → ℂ} {p : ℕ}
    (hpar : ∀ y : 𝔼, y ≠ 0 → h (-y) = (-1 : ℂ) ^ p * h y) (χ : 𝔼 → ℂ) (r : ℝ) :
    sphereWeightIntegral h χ (-r) = (-1 : ℝ) ^ p • sphereWeightIntegral h χ r := by
  have hinv := integral_comp_linearIsometrySphereHomeomorph (n := d) (LinearIsometryEquiv.neg ℝ)
    (fun w : unitSphere d => h (w : 𝔼) * χ (r • (w : 𝔼)))
  simp only [coe_linearIsometrySphereHomeomorph, LinearIsometryEquiv.coe_neg] at hinv
  rw [sphereWeightIntegral, sphereWeightIntegral, ← hinv, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  have hw := coe_unitSphere_ne_zero w
  have hsq : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  dsimp only
  rw [hpar _ hw, smul_neg, ← neg_smul]
  push_cast
  linear_combination (-(h w * χ ((-r) • (w : 𝔼)))) * hsq

/-- **`Φ_h[χ]` decreases rapidly**: `‖Φ_h[χ](r)‖ ≤ C r^{−K}` for `r > 0`, every `K`, `χ` Schwartz. -/
theorem exists_norm_sphereWeightIntegral_le {h : 𝔼 → ℂ} (hh : ContinuousOn h {0}ᶜ)
    (χ : 𝓢(𝔼, ℂ)) (K : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ‖sphereWeightIntegral h χ r‖ ≤ C * r ^ (-(K : ℝ)) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : 𝔼) 1).exists_bound_of_continuousOn
    (hh.mono sphere_subset_compl_zero)
  set S := SchwartzMap.seminorm ℝ K 0 χ
  have hS : 0 ≤ S := apply_nonneg _ _
  refine ⟨max M 0 * S * (sphereMeasure d).real univ,
    mul_nonneg (mul_nonneg (le_max_right _ _) hS) measureReal_nonneg, fun r hr => ?_⟩
  have hb : ∀ w : unitSphere d, ‖h w * χ (r • (w : 𝔼))‖ ≤ max M 0 * S * r ^ (-(K : ℝ)) := by
    intro w
    have hn : ‖r • (w : 𝔼)‖ = r := norm_smul_coe_unitSphere hr.le w
    have h1 := SchwartzMap.norm_pow_mul_le_seminorm ℝ χ K (r • (w : 𝔼))
    rw [hn] at h1
    have h2 : ‖χ (r • (w : 𝔼))‖ ≤ S * r ^ (-(K : ℝ)) := by
      rw [Real.rpow_neg hr.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr K),
        mul_comm]
      exact h1
    rw [norm_mul, mul_assoc]
    exact mul_le_mul ((hM w w.2).trans (le_max_left _ _)) h2 (norm_nonneg _) (le_max_right _ _)
  calc ‖sphereWeightIntegral h χ r‖ ≤ (max M 0 * S * r ^ (-(K : ℝ))) * (sphereMeasure d).real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hb)
    _ = _ := by ring

/-- `x^ν Φ_h[χ](x)` is integrable on `(a, ∞)`, `a > 0`, every `ν`. -/
theorem integrableOn_rpow_smul_sphereWeightIntegral {h : 𝔼 → ℂ} (hh : ContDiffOn ℝ ∞ h {0}ᶜ)
    (χ : 𝓢(𝔼, ℂ)) (ν : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => x ^ ν • sphereWeightIntegral h χ x) (Ioi a) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (ν + 1)
  obtain ⟨C, -, hC⟩ := exists_norm_sphereWeightIntegral_le hh.continuousOn χ K
  have hcont : ContinuousOn (fun x => x ^ ν • sphereWeightIntegral h χ x) (Ioi a) :=
    ContinuousOn.smul (fun x hx => (continuousAt_rpow_const x ν
      (Or.inl (ne_of_gt (ha.trans hx)))).continuousWithinAt)
      (contDiff_sphereWeightIntegral hh (χ.smooth ⊤)).continuous.continuousOn
  refine ((integrableOn_Ioi_rpow_of_lt (show ν - K < -1 by linarith) ha).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
  have hx0 : 0 < x := ha.trans hx
  rw [norm_smul, Real.norm_of_nonneg (rpow_pos_of_pos hx0 ν).le]
  calc x ^ ν * ‖sphereWeightIntegral h χ x‖ ≤ x ^ ν * (C * x ^ (-(K : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC x hx0) (rpow_nonneg hx0.le _)
    _ = C * x ^ (ν - K) := by rw [sub_eq_add_neg, rpow_add hx0]; ring

/-- For `h` homogeneous of degree `s`, `∫ h(rω) χ(rω) dσ = r^s Φ_h[χ](r)`, `r > 0`. -/
theorem integral_sphere_homogeneous_mul {h χ : 𝔼 → ℂ} {s : ℝ}
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : 𝔼, x ≠ 0 → h (t • x) = ((t ^ s : ℝ) : ℂ) * h x) {r : ℝ}
    (hr : 0 < r) :
    ∫ w, h (r • (w : 𝔼)) * χ (r • (w : 𝔼)) ∂sphereMeasure d =
      ((r ^ s : ℝ) : ℂ) * sphereWeightIntegral h χ r := by
  rw [sphereWeightIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [hhom r hr _ (coe_unitSphere_ne_zero w), mul_assoc]

/-- A weight homogeneous of degree `s` and continuous off `0` is bounded by `M |x|^s`. -/
theorem exists_norm_le_rpow_of_homogeneous_off_zero {h : 𝔼 → ℂ} (hh : ContinuousOn h {0}ᶜ) {s : ℝ}
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : 𝔼, x ≠ 0 → h (t • x) = ((t ^ s : ℝ) : ℂ) * h x) :
    ∃ M, 0 ≤ M ∧ ∀ x : 𝔼, x ≠ 0 → ‖h x‖ ≤ M * ‖x‖ ^ s := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : 𝔼) 1).exists_bound_of_continuousOn
    (hh.mono sphere_subset_compl_zero)
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have hn := norm_pos_iff.2 hx
  set u : 𝔼 := ‖x‖⁻¹ • x with hu
  have hu1 : u ∈ Metric.sphere (0 : 𝔼) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hu0 : u ≠ 0 := fun h0 => sphere_subset_compl_zero hu1 h0
  have hxu : x = ‖x‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hxu, hhom _ hn _ hu0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 hu1, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hM u hu1).trans (le_max_left _ _)) (by positivity)

/-- **For `q < d` the finite part is the function** `h`: `⟨Fp r₊^{d−1−q}, Φ_h[χ]⟩ = ∫ h χ`, by polar
coordinates. -/
theorem homogeneousFinitePart_eq_integral (hd : 0 < d) {q : ℕ} (hq : q < d) {h : 𝔼 → ℂ}
    (hh : ContDiffOn ℝ ∞ h {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : 𝔼, x ≠ 0 → h (t • x) = ((t ^ (-(q : ℝ)) : ℝ) : ℂ) * h x)
    (χ : 𝓢(𝔼, ℂ)) : homogeneousFinitePart q h χ = ∫ x, h x * χ x := by
  obtain ⟨M, -, hM⟩ := exists_norm_le_rpow_of_homogeneous_off_zero hh.continuousOn hhom
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact hd)
  have hae : ∀ᵐ x : 𝔼, x ≠ 0 := by
    rw [ae_iff]; simp
  have hint : Integrable (fun x : 𝔼 => h x * χ x) := by
    have hσ : -(Module.finrank ℝ 𝔼 : ℝ) < -(q : ℝ) := by
      rw [finrank_euclideanSpace_fin]; exact neg_lt_neg (by exact_mod_cast hq)
    have hi := (integrable_norm_rpow_mul_schwartz χ hσ).const_mul M
    have hmeas : AEStronglyMeasurable (fun x : 𝔼 => h x * χ x) volume := by
      have := (hh.continuousOn.mul χ.continuous.continuousOn).aestronglyMeasurable (μ := volume)
        isOpen_compl_singleton.measurableSet
      rwa [restrict_compl_singleton] at this
    refine hi.mono' hmeas ?_
    filter_upwards [hae] with x hx
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  rw [homogeneousFinitePart, Nat.sub_eq_zero_of_le hq.le, finitePartE,
    integral_eq_integral_Ioi_sphere hd hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [taylorAtZeroE, Finset.range_zero, Finset.sum_empty, sub_zero]
  rw [integral_sphere_homogeneous_mul hhom hr]
  have hexp : r ^ ((d : ℝ) - 1 - q) = r ^ (d - 1) * r ^ (-(q : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub hd, Nat.cast_one]
    ring_nf
  rw [Complex.real_smul, Complex.real_smul, hexp]
  push_cast
  ring

/-! ## The derivative rule -/

/-- `∑ᵢ ⟨e, eᵢ⟩ T(eᵢ) = T e` for `T : ℝᵈ →L[ℝ] ℂ`. -/
theorem sum_inner_single_smul_clm (T : 𝔼 →L[ℝ] ℂ) (e : 𝔼) :
    ∑ i, ⟪e, EuclideanSpace.single i (1 : ℝ)⟫_ℝ • T (EuclideanSpace.single i 1) = T e := by
  conv_rhs => rw [eq_sum_single e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, EuclideanSpace.inner_single_right]
  simp

open LineDeriv in
/-- **The derivative rule for the finite part**, `d` odd [BDKS05, §5]: for `h` smooth off `0`, of degree
`−q` and parity `(−1)^q` (and `∂_e h` of degree `−q − 1` and parity `(−1)^{q+1}`),
`⟨Fp r₊^{d−2−q}, Φ_{∂_e h}[χ]⟩ = −⟨Fp r₊^{d−1−q}, Φ_h[∂_e χ]⟩` for every Schwartz `χ`. By the
divergence theorem in differential form on the spheres `|x| = r`, the two `ε`-truncated integrals
add up to the flux `−ε^{d−1−q} Φ_{⟨·, e⟩h}[χ](ε)`, whose Hadamard limit is `0` because
`Φ_{⟨·, e⟩h}[χ]` has the parity `(−1)^{q+1}` and `q + 1 − d` that of `q`. -/
theorem homogeneousFinitePart_fderiv (hd : Odd d) {q : ℕ} (e : 𝔼) {h : 𝔼 → ℂ}
    (hh : ContDiffOn ℝ ∞ h {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : 𝔼, x ≠ 0 → h (t • x) = ((t ^ (-(q : ℝ)) : ℝ) : ℂ) * h x)
    (hhom' : ∀ t : ℝ, 0 < t → ∀ x : 𝔼, x ≠ 0 →
      fderiv ℝ h (t • x) e = ((t ^ (-((q : ℝ) + 1)) : ℝ) : ℂ) * fderiv ℝ h x e)
    (hpar : ∀ x : 𝔼, x ≠ 0 → h (-x) = (-1 : ℂ) ^ q * h x)
    (hpar' : ∀ x : 𝔼, x ≠ 0 → fderiv ℝ h (-x) e = (-1 : ℂ) ^ (q + 1) * fderiv ℝ h x e)
    (χ : 𝓢(𝔼, ℂ)) :
    homogeneousFinitePart (q + 1) (fun x => fderiv ℝ h x e) χ =
      -homogeneousFinitePart q h (∂_{e} χ : 𝓢(𝔼, ℂ)) := by
  have hd0 : 0 < d := hd.pos
  obtain ⟨c, hc⟩ := hd
  have hU : IsOpen ({0}ᶜ : Set 𝔼) := isOpen_compl_singleton
  set h' : 𝔼 → ℂ := fun x => fderiv ℝ h x e with hh'def
  have hh' : ContDiffOn ℝ ∞ h' {0}ᶜ :=
    (hh.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  set he : 𝔼 → ℂ := fun x => ((⟪x, e⟫_ℝ : ℝ) : ℂ) * h x with hhedef
  have hhe : ContDiffOn ℝ ∞ he {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)).contDiffOn.mul hh
  set μ : ℝ := (d : ℝ) - 1 - q with hμ
  set A := sphereWeightIntegral h (∂_{e} χ : 𝓢(𝔼, ℂ)) with hAdef
  set B := sphereWeightIntegral h' χ with hBdef
  set Ψ := sphereWeightIntegral he χ with hΨdef
  have hA : ContDiff ℝ ∞ A := contDiff_sphereWeightIntegral hh ((∂_{e} χ).smooth ⊤)
  have hB : ContDiff ℝ ∞ B := contDiff_sphereWeightIntegral hh' (χ.smooth ⊤)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_sphereWeightIntegral hhe (χ.smooth ⊤)
  -- the vector field `F(y) v = ⟨e, v⟩ h(y) χ(y)`
  set G : 𝔼 → ℂ := fun y => h y * χ y with hGdef
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := hh.mul (χ.smooth ⊤).contDiffOn
  set T : ℂ →L[ℝ] 𝔼 →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ 𝔼 ℂ (innerSL ℝ e) with hT
  set F : 𝔼 → 𝔼 →L[ℝ] ℂ := fun y => T (G y) with hFdef
  have hF : ContDiffOn ℝ 1 F {0}ᶜ := (T.contDiff.comp_contDiffOn hG).of_le (by simp)
  have hdiv : ∀ y : 𝔼, y ≠ 0 → ballDiv F y = h' y * χ y + h y * (∂_{e} χ) y := by
    intro y hy
    have hGd : DifferentiableAt ℝ G y :=
      (hG.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hFd : HasFDerivAt F (T.comp (fderiv ℝ G y)) y := T.hasFDerivAt.comp y hGd.hasFDerivAt
    have hhd : DifferentiableAt ℝ h y := (hh.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hGe : fderiv ℝ G y e = h' y * χ y + h y * (∂_{e} χ) y := by
      have := hhd.hasFDerivAt.mul ((χ.smooth ⊤).differentiable (by simp) y).hasFDerivAt
      rw [show G = h * ⇑χ from rfl, this.fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hh'def]
      ring
    rw [ballDiv, hFd.fderiv, ← hGe, ← sum_inner_single_smul_clm (fderiv ℝ G y) e]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hT, ContinuousLinearMap.smulRight_apply]
  have hflux_val : ∀ r : ℝ, 0 < r → sphereFlux F r = r ^ μ • Ψ r := by
    intro r hr
    have hpt : ∀ w : unitSphere d, r ^ (d - 1) • F (r • (w : 𝔼)) (w : 𝔼) =
        ((r ^ (d - 1) * r ^ (-(q : ℝ)) : ℝ) : ℂ) * (he w * χ (r • (w : 𝔼))) := by
      intro w
      simp only [hFdef, hGdef, hT, ContinuousLinearMap.smulRightL_apply_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul, hhedef,
        hhom r hr _ (coe_unitSphere_ne_zero w), real_inner_comm e]
      push_cast
      ring
    rw [sphereFlux, integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
      Complex.real_smul]
    congr 1
    rw [hμ, ← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub hd0, Nat.cast_one]
    ring_nf
  have hderiv : ∀ r : ℝ, 0 < r →
      HasDerivAt (sphereFlux F) (r ^ μ • A r + r ^ (μ - 1) • B r) r := by
    intro r hr
    have h1 := hasDerivAt_sphereFlux hd0 hU hF (a := r / 2) (b := 2 * r) (r := r) (by positivity)
      ⟨by linarith, by linarith⟩ fun x hx h0 => by
        rw [mem_singleton_iff] at h0
        rw [h0, norm_zero] at hx
        linarith [hx.1]
    convert h1 using 1
    have hpt : ∀ w : unitSphere d, ballDiv F (r • (w : 𝔼)) =
        h' (r • (w : 𝔼)) * χ (r • (w : 𝔼)) + h (r • (w : 𝔼)) * (∂_{e} χ) (r • (w : 𝔼)) :=
      fun w => hdiv _ (smul_ne_zero hr.ne' (coe_unitSphere_ne_zero w))
    have hc1 : Continuous fun w : unitSphere d => h' (r • (w : 𝔼)) * χ (r • (w : 𝔼)) :=
      ((hh'.continuousOn.comp_continuous (by fun_prop) fun w =>
        smul_ne_zero hr.ne' (coe_unitSphere_ne_zero w)).mul (χ.continuous.comp (by fun_prop)))
    have hc2 : Continuous fun w : unitSphere d => h (r • (w : 𝔼)) * (∂_{e} χ) (r • (w : 𝔼)) :=
      ((hh.continuousOn.comp_continuous (by fun_prop) fun w =>
        smul_ne_zero hr.ne' (coe_unitSphere_ne_zero w)).mul ((∂_{e} χ).continuous.comp (by fun_prop)))
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add
      (integrable_sphereMeasure_of_continuous hc1) (integrable_sphereMeasure_of_continuous hc2),
      integral_sphere_homogeneous_mul hhom' hr, integral_sphere_homogeneous_mul hhom hr]
    simp only [Complex.real_smul, ← hAdef, ← hBdef]
    have e1 : r ^ μ = r ^ (d - 1) * r ^ (-(q : ℝ)) := by
      rw [hμ, ← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub hd0, Nat.cast_one]
      ring_nf
    have e2 : r ^ (μ - 1) = r ^ (d - 1) * r ^ (-((q : ℝ) + 1)) := by
      rw [hμ, ← Real.rpow_natCast, ← Real.rpow_add hr, Nat.cast_sub hd0, Nat.cast_one]
      congr 1; ring
    rw [e1, e2]
    push_cast
    ring
  have hlim : Tendsto (sphereFlux F) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (μ + 1)
    obtain ⟨C, -, hC⟩ := exists_norm_sphereWeightIntegral_le hhe.continuousOn χ K
    have ht : Tendsto (fun r : ℝ => C * r ^ (-((K : ℝ) - μ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < (K : ℝ) - μ by linarith)).const_mul C
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hflux_val r hr, norm_smul, Real.norm_of_nonneg (rpow_pos_of_pos hr μ).le]
    calc r ^ μ * ‖Ψ r‖ ≤ r ^ μ * (C * r ^ (-(K : ℝ))) :=
          mul_le_mul_of_nonneg_left (hC r hr) (rpow_nonneg hr.le _)
      _ = C * r ^ (-((K : ℝ) - μ)) := by
          rw [show -((K : ℝ) - μ) = μ + -(K : ℝ) by ring, rpow_add hr]; ring
  -- the `ε`-identity
  have hIA : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun x => x ^ μ • A x) (Ioi ε) := fun ε hε =>
    integrableOn_rpow_smul_sphereWeightIntegral hh (∂_{e} χ) μ hε
  have hIB : ∀ ε : ℝ, 0 < ε → IntegrableOn (fun x => x ^ (μ - 1) • B x) (Ioi ε) := fun ε hε =>
    integrableOn_rpow_smul_sphereWeightIntegral hh' χ (μ - 1) hε
  have hflux : ∀ ε : ℝ, 0 < ε → (∫ x in Ioi ε, x ^ μ • A x) + (∫ x in Ioi ε, x ^ (μ - 1) • B x) =
      -(ε ^ μ • Ψ ε) := by
    intro ε hε
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto (f := sphereFlux F)
      (f' := fun x => x ^ μ • A x + x ^ (μ - 1) • B x) (a := ε) (m := 0)
      (hderiv ε hε).continuousAt.continuousWithinAt (fun x hx => hderiv x (hε.trans hx))
      ((hIA ε hε).add (hIB ε hε)) hlim
    rw [integral_add (hIA ε hε) (hIB ε hε)] at hI
    rw [hI, zero_sub, hflux_val ε hε]
  -- the Hadamard limits
  have hHA : HasHadamardLimit (fun ε => ∫ x in Ioi ε, x ^ μ • A x)
      (homogeneousFinitePart q h (∂_{e} χ : 𝓢(𝔼, ℂ))) := by
    refine hasHadamardLimit_integral_Ioi hA (hIA 1 one_pos) ?_
    by_cases hqd : q < d
    · refine Or.inl ⟨Nat.sub_eq_zero_of_le hqd.le, ?_⟩
      have : (q : ℝ) + 1 ≤ d := by exact_mod_cast hqd
      linarith
    · push Not at hqd
      refine Or.inr ⟨by rw [hμ, Nat.cast_sub hqd]; ring, ?_⟩
      exact iteratedDeriv_eq_zero_of_neg (p := q) (sphereWeightIntegral_neg hpar _)
        ⟨q - c - 1, by omega⟩
  have hμ1 : (d : ℝ) - 1 - ((q + 1 : ℕ) : ℝ) = μ - 1 := by rw [hμ]; push_cast; ring
  have hHB : HasHadamardLimit (fun ε => ∫ x in Ioi ε, x ^ (μ - 1) • B x)
      (homogeneousFinitePart (q + 1) h' χ) := by
    rw [homogeneousFinitePart, hμ1]
    refine hasHadamardLimit_integral_Ioi hB (hIB 1 one_pos) ?_
    by_cases hqd : q + 1 < d
    · refine Or.inl ⟨Nat.sub_eq_zero_of_le hqd.le, ?_⟩
      have : (q : ℝ) + 1 + 1 ≤ d := by exact_mod_cast hqd
      linarith
    · push Not at hqd
      refine Or.inr ⟨by rw [hμ, Nat.cast_sub hqd]; push_cast; ring, ?_⟩
      exact iteratedDeriv_eq_zero_of_neg (p := q + 1) (sphereWeightIntegral_neg hpar' _)
        ⟨q - c, by omega⟩
  have hparE : ∀ x : 𝔼, x ≠ 0 → he (-x) = (-1 : ℂ) ^ (q + 1) * he x := fun x hx => by
    simp only [hhedef, inner_neg_left, hpar x hx]
    push_cast
    ring
  have hHΨ : HasHadamardLimit (fun ε => ε ^ μ • Ψ ε) 0 := by
    refine hasHadamardLimit_rpow_smul hΨ (N := q + 1 - d) ?_
    by_cases hqd : q + 1 < d
    · refine Or.inl ?_
      have : (q : ℝ) + 1 + 1 ≤ d := by exact_mod_cast hqd
      linarith
    · push Not at hqd
      refine Or.inr ⟨by rw [hμ, Nat.cast_sub hqd]; push_cast; ring, ?_⟩
      exact iteratedDeriv_eq_zero_of_neg (p := q + 1) (sphereWeightIntegral_neg hparE _)
        ⟨q - c, by omega⟩
  have hsum := (hHA.add hHB).congr' (g := fun ε => -(ε ^ μ • Ψ ε)) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hflux ε hε)
  have huniq := hsum.unique (by simpa using hHΨ.neg)
  linear_combination huniq

/-! ## The derivatives of `⟨x, m⟩/|x|²` -/

section Weights

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **`∂_e^j(⟨x, m⟩/|x|²)` has the parity `(−1)^{j+1}`**, off `0`. -/
theorem innerNormSqInvDeriv_neg (e m : V) (j : ℕ) {x : V} (hx : x ≠ 0) :
    innerNormSqInvDeriv e m j (-x) = (-1 : ℂ) ^ (j + 1) * innerNormSqInvDeriv e m j x := by
  induction j generalizing x with
  | zero =>
    simp only [innerNormSqInvDeriv, inner_neg_left, norm_neg]
    push_cast
    ring
  | succ j ih =>
    have hU : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton
    have hev : (fun y => innerNormSqInvDeriv e m j (-y)) =ᶠ[𝓝 x]
        fun y => (-1 : ℂ) ^ (j + 1) * innerNormSqInvDeriv e m j y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hnx : -x ≠ 0 := neg_ne_zero.2 hx
    have h1 : HasFDerivAt (fun y => innerNormSqInvDeriv e m j (-y))
        ((fderiv ℝ (innerNormSqInvDeriv e m j) (-x)).comp (-ContinuousLinearMap.id ℝ V)) x :=
      (differentiableAt_innerNormSqInvDeriv e m j hnx).hasFDerivAt.comp x (hasFDerivAt_id x).neg
    have h2 := hev.fderiv_eq (𝕜 := ℝ)
    rw [h1.fderiv, fderiv_const_mul (differentiableAt_innerNormSqInvDeriv e m j hx)] at h2
    have h3 := congrArg (fun L => L e) h2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_apply, smul_eq_mul] at h3
    simp only [innerNormSqInvDeriv]
    linear_combination -h3

/-- **`∂_e^j(⟨x, m⟩/|x|²)` commutes with linear isometries**: `∂_{Le}^j(⟨y, Lm⟩/|y|²)(Lx) =
∂_e^j(⟨x, m⟩/|x|²)(x)`, off `0`. -/
theorem innerNormSqInvDeriv_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) (e m : V) (j : ℕ) {x : V} (hx : x ≠ 0) :
    innerNormSqInvDeriv (L e) (L m) j (L x) = innerNormSqInvDeriv e m j x := by
  induction j generalizing x with
  | zero => simp [innerNormSqInvDeriv, LinearIsometryEquiv.inner_map_map]
  | succ j ih =>
    have hU : IsOpen ({0}ᶜ : Set V) := isOpen_compl_singleton
    have hev : (fun y => innerNormSqInvDeriv (L e) (L m) j (L y)) =ᶠ[𝓝 x]
        innerNormSqInvDeriv e m j := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hLx : L x ≠ 0 := (L.map_ne_zero_iff).2 hx
    have h1 : HasFDerivAt (fun y => innerNormSqInvDeriv (L e) (L m) j (L y))
        ((fderiv ℝ (innerNormSqInvDeriv (L e) (L m) j) (L x)).comp
          (L.toContinuousLinearEquiv : V →L[ℝ] W)) x :=
      (differentiableAt_innerNormSqInvDeriv (L e) (L m) j hLx).hasFDerivAt.comp x
        (L.toContinuousLinearEquiv : V →L[ℝ] W).hasFDerivAt
    have h2 := hev.fderiv_eq (𝕜 := ℝ)
    rw [h1.fderiv] at h2
    have h3 := congrArg (fun T => T e) h2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h3
    simp only [innerNormSqInvDeriv]
    exact h3

end Weights

open LineDeriv in
/-- **For `d` odd, the distributional derivative `∂_e^j(⟨x, m⟩/|x|²)` is its own finite part**, every
`j`: `⟨Fp r₊^{d−2−j}, Φ_{∂_e^j w}[χ]⟩ = (−1)^j ∫ w ∂_e^j χ`, `w = ⟨x, m⟩/|x|²`, by the derivative rule;
for `j + 1 < d` both are `∫ ∂_e^j w χ`. -/
theorem homogeneousFinitePart_innerNormSqInvDeriv (hd : Odd d) (hd1 : 1 < d) (e m : 𝔼) (j : ℕ)
    (χ : 𝓢(𝔼, ℂ)) :
    homogeneousFinitePart (j + 1) (innerNormSqInvDeriv e m j) χ =
      (-1) ^ j * ∫ x, innerNormSqInvDeriv e m 0 x * ((fun ψ : 𝓢(𝔼, ℂ) => ∂_{e} ψ)^[j] χ) x := by
  induction j generalizing χ with
  | zero =>
    rw [pow_zero, one_mul, Function.iterate_zero, id]
    refine homogeneousFinitePart_eq_integral hd.pos (by omega)
      (contDiffOn_innerNormSqInvDeriv e m 0) (fun t ht x hx => ?_) χ
    rw [innerNormSqInvDeriv_smul e m 0 ht hx]
    norm_num
  | succ j ih =>
    have h1 := homogeneousFinitePart_fderiv hd (q := j + 1) e (h := innerNormSqInvDeriv e m j)
      (contDiffOn_innerNormSqInvDeriv e m j)
      (fun t ht x hx => by rw [innerNormSqInvDeriv_smul e m j ht hx]; norm_num)
      (fun t ht x hx => by
        have := innerNormSqInvDeriv_smul e m (j + 1) ht hx
        simp only [innerNormSqInvDeriv] at this
        rw [this])
      (fun x hx => innerNormSqInvDeriv_neg e m j hx)
      (fun x hx => by
        have := innerNormSqInvDeriv_neg e m (j + 1) hx
        simp only [innerNormSqInvDeriv] at this
        exact this)
      χ
    have hdef : innerNormSqInvDeriv e m (j + 1) =
        fun x => fderiv ℝ (innerNormSqInvDeriv e m j) x e := rfl
    rw [hdef, h1, ih, Function.iterate_succ_apply]
    ring

open LineDeriv in
/-- `∂_{Le}(χ ∘ L⁻¹) = (∂_e χ) ∘ L⁻¹` for a linear isometry `L`, iterated. -/
theorem iterate_lineDerivOp_compCLM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : V ≃ₗᵢ[ℝ] 𝔼) (e : V) (j : ℕ) (χ : 𝓢(V, ℂ)) :
    (fun ψ : 𝓢(𝔼, ℂ) => ∂_{L e} ψ)^[j]
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm.toContinuousLinearEquiv χ) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm.toContinuousLinearEquiv
        ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] χ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, ContinuousLinearEquiv.comp_right_fderiv,
      Function.comp_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    simp

open LineDeriv in
/-- **For `d` odd, the distributional derivative `∂_e^j(⟨x, m⟩/|x|²)` is its own finite part**, on a
`d`-dimensional inner product space `V`, read in `ℝᵈ` through any linear isometry `L : V → ℝᵈ`:
`⟨Fp r₊^{d−2−j}, ∫_{S^{d−1}} ∂_e^j w(L⁻¹ω) χ(L⁻¹(rω)) dσ⟩ = (−1)^j ∫_V w ∂_e^j χ`. -/
theorem homogeneousFinitePart_innerNormSqInvDeriv_comp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hd : Odd d) (hd1 : 1 < d) (L : V ≃ₗᵢ[ℝ] 𝔼) (e m : V) (j : ℕ) (χ : 𝓢(V, ℂ)) :
    homogeneousFinitePart (j + 1) (fun y => innerNormSqInvDeriv e m j (L.symm y))
        (fun y => χ (L.symm y)) =
      (-1) ^ j * ∫ x, innerNormSqInvDeriv e m 0 x * ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] χ) x := by
  set χ' : 𝓢(𝔼, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm.toContinuousLinearEquiv χ with hχ'
  have hχ'f : (fun y => χ (L.symm y)) = ⇑χ' := rfl
  rw [hχ'f, homogeneousFinitePart_congr (h₂ := innerNormSqInvDeriv (L e) (L m) j) (fun y hy => by
      have := innerNormSqInvDeriv_map L e m j ((L.symm.map_ne_zero_iff).2 hy)
      simpa using this.symm),
    homogeneousFinitePart_innerNormSqInvDeriv hd hd1, iterate_lineDerivOp_compCLM]
  congr 1
  have hmp := (LinearIsometryEquiv.measurePreserving L).integral_comp
    L.toHomeomorph.measurableEmbedding (fun y => innerNormSqInvDeriv (L e) (L m) 0 y *
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm.toContinuousLinearEquiv
        ((fun ψ : 𝓢(V, ℂ) => ∂_{e} ψ)^[j] χ)) y)
  rw [← hmp]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
  congr 1
  simp [innerNormSqInvDeriv, LinearIsometryEquiv.inner_map_map]

end ClassicalAnalysis
