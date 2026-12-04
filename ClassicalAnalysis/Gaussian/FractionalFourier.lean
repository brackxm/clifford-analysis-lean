/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.ComplexMehlerTransform
public import ClassicalAnalysis.Gaussian.GaussianDerivativeFilters

/-!
# The fractional Fourier transform on the line and Mehler's formula

[BDeKS07, §3]. The Hermite functions `hₙ(x) = Hₙ(x) e^{−x²/2}` of
`ClassicalAnalysis/Gaussian/HermiteFunctions.lean` against Mehler's kernel `K_w` of
`ClassicalAnalysis/Gaussian/ComplexMehlerKernel.lean`, `|w| ≤ 1`, `w² ≠ 1`:

* `integral_complexMehlerKernel_hermiteFunction` — **`∫ K_w(ξ, x) hₙ(x) dx = wⁿ hₙ(ξ)`**, by the
  recurrence `x hₙ = (hₙ₊₁ + 2n hₙ₋₁)/2` and integration by parts against `K_w`;
* `hermiteLineC_isHilbertSum`, `fractionalFourier`, `fractionalFourier_hermiteLp` — **the fractional
  Fourier transform** `𝓕^a = exp(−iα𝓗)`, `α = aπ/2`: the multiplier `e^{−inα}` of
  `L²(ℝ, ℂ) = ⨁̂ₙ ℂ hₙ`; `fractionalFourier_zero`, `fractionalFourier_add_two_pi`,
  `fractionalFourier_pi`, `fractionalFourier_neg_pi` (`𝓕⁰ = I`, `2π`-periodic, `𝓕^{±π}` the parity),
  `fractionalFourier_pi_div_two_ae_eq` (`𝓕¹` the Fourier transform);
* `hermiteGaussFunction`, `integral_hermiteGaussFunction_mul`, `unitaryFourierIntegral_hermiteGaussFunction`
  — `φₙ = 2^{1/4}(2ⁿ n!)^{−1/2} e^{−x²/2} Hₙ`, orthonormal for `(2π)^{−1/2} ∫`, with
  `𝓕 φₙ = e^{−inπ/2} φₙ`; `hasSum_hermiteGaussCoeff`, `hermiteGaussCoeff_eq`,
  `hasSum_fractionalFourier_hermiteGauss` — the expansion `f = ∑ aₙ φₙ`, the coefficients (3) and
  `𝓕^a f = ∑ aₙ e^{−inα} φₙ` (4);
* `fractionalFourier_ae_eq`, `fractionalFourier_ae_eq_chirp` — **the integral representation (5)**
  for `f ∈ L¹ ∩ L²`, and its chirp form for `0 < |α| < π` (`complexMehlerKernel_exp_neg_I`);
* `hasSum_normalizedHermiteFunction_mehler`, `hasSum_physHermite_mehler` — **Mehler's formula**
  `∑ wⁿ Hₙ(ξ)Hₙ(x)/(2ⁿ n! √π) = exp((2xξw − w²(ξ² + x²))/(1 − w²))/√(π(1 − w²))` pointwise for
  `|w| < 1`; `hasSum_fractionalFourier_inner` — for `|w| = 1`, as a kernel identity;
* `halfOscillator`, `hasSum_exp_halfOscillator_hermiteFunction`, `hasDerivAt_exp_hermiteFunction` —
  `𝓗 = −½(d²/dx² − x² + 1)`, `𝓗hₙ = nhₙ`, the operator exponential as a power series;
  `physHermite_ode`, `physHermite_recurrence` — `Hₙ″ − 2xHₙ′ + 2nHₙ = 0`, `Hₙ₊₂ + 2(n + 1)Hₙ − 2xHₙ₊₁ = 0`;
* `tensorFractionalFourier`, `tensorFractionalFourier_const` — the tensorial `𝓕^{a₁,…,aₘ}` on `ℝᵐ`, and
  `𝓕^{a,…,a} = S_{e^{−iα}}`.

Classical (Mehler 1866; Namias 1980; McBride–Kerr 1987). See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

namespace ClassicalAnalysis

theorem real_inner_one_right' (x : ℝ) : ⟪x, (1 : ℝ)⟫ = x := by simp

theorem hasLineDerivAt_ofReal_hermiteFunction (n : ℕ) (x : ℝ) :
    HasLineDerivAt ℝ (fun x : ℝ => ((hermiteFunction n x : ℝ) : ℂ))
      (((x * hermiteFunction n x - hermiteFunction (n + 1) x : ℝ) : ℂ)) x 1 := by
  have h := (hasDerivAt_hermiteFunction n x).ofReal_comp
  have := h.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  simpa using this

/-- `x hₙ = (hₙ₊₁ + 2n hₙ₋₁)/2`. -/
theorem mul_hermiteFunction_eq (n : ℕ) (x : ℝ) :
    x * hermiteFunction (n + 1) x =
      (hermiteFunction (n + 2) x + 2 * (n + 1) * hermiteFunction n x) / 2 := by
  rw [hermiteFunction_add_two]; ring

theorem integrable_ofReal_hermiteFunction (n : ℕ) :
    Integrable fun x : ℝ => ((hermiteFunction n x : ℝ) : ℂ) :=
  (integrable_hermiteFunction n).ofReal

/-- **The Hermite functions are eigenfunctions of Mehler's integral operator**:
`∫ K_w(y, x) hₙ(x) dx = wⁿ hₙ(y)` for `|w| ≤ 1`, `w² ≠ 1`. -/
theorem integral_complexMehlerKernel_hermiteFunction {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1)
    (n : ℕ) (y : ℝ) :
    ∫ x, complexMehlerKernel ℝ w y x * (hermiteFunction n x : ℂ) = w ^ n * (hermiteFunction n y : ℂ) := by
  have hne := one_sub_sq_ne_zero hw hw2
  have hβ := one_add_two_mul_mehlerA_ne_zero hne
  have h1A := one_sub_two_mul_mehlerA hne
  have hB := mehlerB_eq hne
  set T : ℕ → ℂ := fun k => ∫ x, complexMehlerKernel ℝ w y x * (hermiteFunction k x : ℂ) with hT
  -- the integration by parts identity for `hₖ`
  have hibp : ∀ k : ℕ, (∫ x, complexMehlerKernel ℝ w y x * ((x * hermiteFunction k x : ℝ) : ℂ)) - T (k + 1) =
      2 * mehlerA w * (∫ x, complexMehlerKernel ℝ w y x * ((x * hermiteFunction k x : ℝ) : ℂ)) -
        mehlerB w * y * T k := by
    intro k
    have h := integral_complexMehlerKernel_smul_lineDeriv (V := ℝ) (E := ℂ) hw hw2
      (f := fun x : ℝ => ((hermiteFunction k x : ℝ) : ℂ)) (v := 1)
      (hasLineDerivAt_ofReal_hermiteFunction k) (integrable_ofReal_hermiteFunction k)
      (((integrable_mul_hermiteFunction k).sub (integrable_hermiteFunction (k + 1))).ofReal)
      (by
        simp_rw [real_inner_one_right', smul_eq_mul, ← Complex.ofReal_mul]
        exact (integrable_mul_hermiteFunction k).ofReal (𝕜 := ℂ)) y
    simp only [smul_eq_mul, real_inner_one_right'] at h
    have e1 : ∀ x : ℝ, complexMehlerKernel ℝ w y x * ((x * hermiteFunction k x - hermiteFunction (k + 1) x : ℝ) : ℂ) =
        complexMehlerKernel ℝ w y x * ((x * hermiteFunction k x : ℝ) : ℂ) -
          complexMehlerKernel ℝ w y x * (hermiteFunction (k + 1) x : ℂ) := by
      intro x; push_cast; ring
    have e2 : ∀ x : ℝ, complexMehlerKernel ℝ w y x * ((x : ℂ) * (hermiteFunction k x : ℂ)) =
        complexMehlerKernel ℝ w y x * ((x * hermiteFunction k x : ℝ) : ℂ) := by
      intro x; push_cast; ring
    simp_rw [e1, e2] at h
    rw [integral_sub] at h
    · rw [h]
    · exact integrable_complexMehlerKernel_smul hw hw2 y (integrable_mul_hermiteFunction k).ofReal
    · exact integrable_complexMehlerKernel_smul hw hw2 y (integrable_ofReal_hermiteFunction (k + 1))
  set X : ℕ → ℂ := fun k => ∫ x, complexMehlerKernel ℝ w y x * ((x * hermiteFunction k x : ℝ) : ℂ)
    with hXdef
  have iK : ∀ k, Integrable fun x : ℝ => complexMehlerKernel ℝ w y x * (hermiteFunction k x : ℂ) :=
    fun k => integrable_complexMehlerKernel_smul hw hw2 y (integrable_ofReal_hermiteFunction k)
  have hX : ∀ k, X (k + 1) = (T (k + 2) + 2 * (k + 1) * T k) / 2 := by
    intro k
    have e : ∀ x : ℝ, complexMehlerKernel ℝ w y x * ((x * hermiteFunction (k + 1) x : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (complexMehlerKernel ℝ w y x * (hermiteFunction (k + 2) x : ℂ)) +
          (k + 1 : ℂ) * (complexMehlerKernel ℝ w y x * (hermiteFunction k x : ℂ)) := by
      intro x; rw [mul_hermiteFunction_eq]; push_cast; ring
    simp only [hXdef, hT]
    simp_rw [e]
    rw [integral_add ((iK _).const_mul _) ((iK _).const_mul _), integral_const_mul, integral_const_mul]
    ring
  have hX0 : X 0 = T 1 / 2 := by
    have e : ∀ x : ℝ, complexMehlerKernel ℝ w y x * ((x * hermiteFunction 0 x : ℝ) : ℂ) =
        (1 / 2 : ℂ) * (complexMehlerKernel ℝ w y x * (hermiteFunction 1 x : ℂ)) := by
      intro x
      have : hermiteFunction 1 x = 2 * x * hermiteFunction 0 x := by
        simp [hermiteFunction]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
      rw [this]; push_cast; ring
    simp only [hXdef, hT]
    simp_rw [e]
    rw [integral_const_mul]; ring
  have hT0 : T 0 = (hermiteFunction 0 y : ℂ) := by
    simp only [hT, hermiteFunction_zero]
    have := integral_complexMehlerKernel_mul_gaussian (V := ℝ) hw hw2 y
    simp only [Real.norm_eq_abs, sq_abs] at this
    rw [← this]
  have hh1 : hermiteFunction 1 y = 2 * y * hermiteFunction 0 y := by
    simp [hermiteFunction]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
  have hT1 : T 1 = w * (hermiteFunction 1 y : ℂ) := by
    have h := hibp 0
    change X 0 - T (0 + 1) = 2 * mehlerA w * X 0 - mehlerB w * y * T 0 at h
    rw [hX0, hT0] at h
    have hβ2 : (1 + 2 * mehlerA w) / 2 ≠ 0 := div_ne_zero hβ two_ne_zero
    apply mul_left_cancel₀ hβ2
    rw [hh1]; push_cast
    linear_combination (-1 : ℂ) * h + (y * (hermiteFunction 0 y : ℂ)) * hB
  have key : ∀ n, T n = w ^ n * (hermiteFunction n y : ℂ) ∧
      T (n + 1) = w ^ (n + 1) * (hermiteFunction (n + 1) y : ℂ) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using hT0, by simpa using hT1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hibp (n + 1)
      change X (n + 1) - T (n + 1 + 1) = 2 * mehlerA w * X (n + 1) - mehlerB w * y * T (n + 1) at h
      rw [hX n, ih.1, ih.2, show n + 1 + 1 = n + 2 by ring] at h
      apply mul_left_cancel₀ hβ
      rw [show n + 1 + 1 = n + 2 by ring, hermiteFunction_add_two]
      push_cast
      linear_combination (-2 : ℂ) * h + (2 * y * w ^ (n + 1) * (hermiteFunction (n + 1) y : ℂ)) * hB +
        (2 * (n + 1) * w ^ n * (hermiteFunction n y : ℂ)) * h1A
  exact (key n).1

/-! ## The fractional Fourier transform on `L²(ℝ)` -/

/-- The lines `ℂ hₙ` of `L²(ℝ, ℂ)`. -/
noncomputable def hermiteLineC (n : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) := ℂ ∙ hermiteLp n

instance (n : ℕ) : CompleteSpace (hermiteLineC n) := by unfold hermiteLineC; infer_instance

instance (n : ℕ) : (hermiteLineC n).HasOrthogonalProjection := by unfold hermiteLineC; infer_instance

theorem hermiteLp_mem_hermiteLineC (n : ℕ) : hermiteLp n ∈ hermiteLineC n :=
  Submodule.mem_span_singleton_self _

/-- **`L²(ℝ, ℂ) = ⨁̂ₙ ℂ hₙ`**. -/
theorem hermiteLineC_isHilbertSum :
    IsHilbertSum ℂ (fun n => hermiteLineC n) fun n => (hermiteLineC n).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.2 fun j k hjk => ?_) ?_
  · change hermiteLineC j ⟂ hermiteLineC k
    rw [hermiteLineC, hermiteLineC, Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    exact inner_hermiteLp_of_ne hjk
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro F hF
    exact eq_zero_of_inner_hermiteLp fun k => Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem k (Submodule.mem_span_singleton_self _)) hF

/-- The elements of `ℂ hₙ` are eigenfunctions of every `S_w` with eigenvalue `wⁿ`. -/
theorem isComplexMehlerEigen_hermiteLineC (n : ℕ) :
    ∀ v ∈ hermiteLineC n, IsComplexMehlerEigen ℝ v n := by
  intro v hv
  rw [hermiteLineC, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv
  have hae : (hermiteLp n : ℝ → ℂ) =ᵐ[volume] fun x => ((hermiteFunction n x : ℝ) : ℂ) := by
    have h := (memLp_hermiteFunction n).ofReal (K := ℂ)
    exact h.coeFn_toLp
  have h0 : IsComplexMehlerEigen ℝ (hermiteLp n) n := by
    refine ⟨fun x => ((hermiteFunction n x : ℝ) : ℂ), integrable_ofReal_hermiteFunction n, hae, ?_⟩
    intro w hw hw2 x
    rw [complexMehlerTransform]
    simp only [smul_eq_mul]
    exact integral_complexMehlerKernel_hermiteFunction hw hw2 n x
  exact h0.smul c

/-- **The fractional Fourier transform** `𝓕^a = exp(−iα𝓗)`, `α = aπ/2`, on `L²(ℝ, ℂ)`: the
multiplier `e^{−inα}` on `ℂ hₙ`. -/
noncomputable def fractionalFourier (α : ℝ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  complexMehlerMultiplier hermiteLineC_isHilbertSum id (Complex.exp (-(Complex.I * α)))
    (norm_cexp_neg_I_mul α).le

/-- **(2)**: `𝓕^a hₙ = e^{−inα} hₙ`. -/
theorem fractionalFourier_hermiteLp (α : ℝ) (n : ℕ) :
    fractionalFourier α (hermiteLp n) = Complex.exp (-(Complex.I * n * α)) • hermiteLp n := by
  rw [fractionalFourier, complexMehlerMultiplier_of_mem _ _ _ (hermiteLp_mem_hermiteLineC n),
    id, ← Complex.exp_nat_mul]
  congr 2; ring

/-- **(5)**: the integral representation `𝓕^a f(ξ) = ∫ K_{e^{−iα}}(ξ, x) f(x) dx` for almost every `ξ`,
`f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem fractionalFourier_ae_eq (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1) {f : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f :=
  complexMehlerMultiplier_ae_eq _ _ _ hα (fun n => isComplexMehlerEigen_hermiteLineC n) hf1 hf2

/-- `𝓕⁰ = I`. -/
theorem fractionalFourier_zero : fractionalFourier 0 = ContinuousLinearMap.id ℂ _ :=
  continuousLinearMap_ext_of_isHilbertSum hermiteLineC_isHilbertSum fun n v hv => by
    rw [fractionalFourier, complexMehlerMultiplier_of_mem _ _ _ hv]
    simp

/-- The definition is taken modulo `2π`: `𝓕^{α + 2π} = 𝓕^α`. -/
theorem fractionalFourier_add_two_pi (α : ℝ) : fractionalFourier (α + 2 * Real.pi) = fractionalFourier α :=
  continuousLinearMap_ext_of_isHilbertSum hermiteLineC_isHilbertSum fun n v hv => by
    rw [fractionalFourier, fractionalFourier, complexMehlerMultiplier_of_mem _ _ _ hv,
      complexMehlerMultiplier_of_mem _ _ _ hv]
    congr 2
    rw [show -(Complex.I * ((α + 2 * Real.pi : ℝ) : ℂ)) = -(Complex.I * α) - 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem hermiteFunction_neg (n : ℕ) (x : ℝ) : hermiteFunction n (-x) = (-1) ^ n * hermiteFunction n x := by
  rw [← physHermite_mul_exp, ← physHermite_mul_exp, physHermite_neg, neg_sq, mul_assoc]

/-- The parity operator `f ↦ f(−·)` on the Hermite functions: `hₙ(−·) = (−1)ⁿ hₙ`. -/
theorem parityL2_hermiteLp (n : ℕ) : parityL2 ℝ ℂ (hermiteLp n) = ((-1 : ℂ) ^ n) • hermiteLp n := by
  have hae : (hermiteLp n : ℝ → ℂ) =ᵐ[volume] fun x => ((hermiteFunction n x : ℝ) : ℂ) := by
    have h := (memLp_hermiteFunction n).ofReal (K := ℂ)
    exact h.coeFn_toLp
  refine Lp.ext ?_
  change (Lp.compMeasurePreserving _ _ (hermiteLp n) : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_compMeasurePreserving (hermiteLp n) (Measure.measurePreserving_neg volume),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hae,
    Lp.coeFn_smul ((-1 : ℂ) ^ n) (hermiteLp n), hae] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4, Function.comp_apply, hermiteFunction_neg]
  push_cast; rfl

/-- **`𝓕^π` is the parity operator**: `𝓕^{±π} f(ξ) = f(−ξ)`. -/
theorem fractionalFourier_pi : fractionalFourier Real.pi = (parityL2 ℝ ℂ).toContinuousLinearMap :=
  continuousLinearMap_ext_of_isHilbertSum hermiteLineC_isHilbertSum fun n v hv => by
    rw [hermiteLineC, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [map_smul, map_smul, fractionalFourier, complexMehlerMultiplier_of_mem _ _ _ (hermiteLp_mem_hermiteLineC n),
      LinearIsometry.coe_toContinuousLinearMap, parityL2_hermiteLp, id]
    congr 2
    rw [show -(Complex.I * (Real.pi : ℂ)) = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one]

theorem fractionalFourier_neg_pi : fractionalFourier (-Real.pi) = (parityL2 ℝ ℂ).toContinuousLinearMap := by
  rw [← fractionalFourier_pi, ← fractionalFourier_add_two_pi (-Real.pi)]
  ring_nf

/-- **`𝓕¹` is the Fourier transform**: `𝓕^{π/2} f = F f` a.e. for `f ∈ L¹ ∩ L²`,
`F f(ξ) = (2π)^{−1/2} ∫ f(x) e^{−iξx} dx`. -/
theorem fractionalFourier_pi_div_two_ae_eq {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier (Real.pi / 2) (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] unitaryFourierIntegral f := by
  have hw : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    have := cexp_neg_I_pi_div_two_mul_nat 1
    simpa using this
  have hw2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) ^ 2 ≠ 1 := by
    rw [hw, neg_sq, Complex.I_sq]; norm_num
  filter_upwards [fractionalFourier_ae_eq _ hw2 hf1 hf2] with ξ h
  rw [h, hw, complexMehlerTransform, unitaryFourierIntegral, ← integral_smul]
  congr 1; funext x
  rw [complexMehlerKernel_neg_I, Module.finrank_self, ← smul_smul, Complex.coe_smul]

/-! ## The normalized Hermite–Gauss functions `φₙ` -/

/-- The constant `2^{1/4}/√(2ⁿ n!)`. -/
noncomputable def hermiteGaussConst (n : ℕ) : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) / √(2 ^ n * n.factorial)

/-- **The normalized Hermite–Gauss functions** `φₙ(x) = 2^{1/4}/√(2ⁿ n!) e^{−x²/2} Hₙ(x)`. -/
noncomputable def hermiteGaussFunction (n : ℕ) (x : ℝ) : ℝ := hermiteGaussConst n * hermiteFunction n x

theorem hermiteGaussFunction_eq (n : ℕ) (x : ℝ) :
    hermiteGaussFunction n x =
      (2 : ℝ) ^ (1 / 4 : ℝ) / √(2 ^ n * n.factorial) * Real.exp (-(x ^ 2) / 2) * physHermite n x := by
  rw [hermiteGaussFunction, hermiteGaussConst, ← physHermite_mul_exp]; ring

theorem hermiteGaussConst_sq (n : ℕ) : hermiteGaussConst n ^ 2 = √2 / (2 ^ n * n.factorial) := by
  rw [hermiteGaussConst, div_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow]
  norm_num

/-- **Orthonormality**: `(2π)^{−1/2} ∫ φₙ φₖ = δₙₖ`. -/
theorem integral_hermiteGaussFunction_mul (n k : ℕ) :
    (√(2 * Real.pi))⁻¹ * ∫ x, hermiteGaussFunction n x * hermiteGaussFunction k x = if n = k then 1 else 0 := by
  have e : ∀ x, hermiteGaussFunction n x * hermiteGaussFunction k x =
      hermiteGaussConst n * hermiteGaussConst k * (hermiteFunction n x * hermiteFunction k x) := by
    intro x; simp only [hermiteGaussFunction]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_hermiteFunction_mul]
  split_ifs with h
  · subst h
    rw [← sq, hermiteGaussConst_sq, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    field_simp
  · simp

/-- **The eigenvalue equation** `𝓕 φₙ = e^{−inπ/2} φₙ`, `𝓕 f(ξ) = (2π)^{−1/2} ∫ f(x) e^{−iξx} dx`. -/
theorem unitaryFourierIntegral_hermiteGaussFunction (n : ℕ) (ξ : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteGaussFunction n x : ℂ)) ξ =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * n : ℝ) : ℂ))) * (hermiteGaussFunction n ξ : ℂ) := by
  have h := unitaryFourierIntegral_hermiteFunction n ξ
  have e : (fun x => (hermiteGaussFunction n x : ℂ)) = fun x => (hermiteGaussConst n : ℂ) • (hermiteFunction n x : ℂ) := by
    funext x; simp [hermiteGaussFunction, smul_eq_mul]
  have hs : unitaryFourierIntegral (fun x => (hermiteGaussConst n : ℂ) • (hermiteFunction n x : ℂ)) ξ =
      (hermiteGaussConst n : ℂ) • unitaryFourierIntegral (fun x => (hermiteFunction n x : ℂ)) ξ := by
    simp only [unitaryFourierIntegral, smul_comm _ (hermiteGaussConst n : ℂ)]
    rw [integral_smul, smul_comm]
  rw [e, hs, h, cexp_neg_I_pi_div_two_mul_nat, hermiteGaussFunction, smul_eq_mul]
  push_cast; ring

/-- `φₙ` in `L²(ℝ, ℂ)`. -/
noncomputable def hermiteGaussFunctionLp (n : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((hermiteGaussConst n : ℝ) : ℂ) • hermiteLp n

/-- **(2)**: `𝓕^a φₙ = e^{−inα} φₙ = λ_aⁿ φₙ`. -/
theorem fractionalFourier_hermiteGaussFunctionLp (α : ℝ) (n : ℕ) :
    fractionalFourier α (hermiteGaussFunctionLp n) = Complex.exp (-(Complex.I * n * α)) • hermiteGaussFunctionLp n := by
  rw [hermiteGaussFunctionLp, map_smul, fractionalFourier_hermiteLp, smul_comm]

/-- The coefficients `aₙ = (2π)^{−1/2} ∫ φₙ f`. -/
noncomputable def hermiteGaussCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) : ℂ :=
  ((√(2 * Real.pi))⁻¹ : ℝ) * ∫ x, (hermiteGaussFunction n x : ℂ) * f x

theorem inner_hermiteLp_eq_integral (n : ℕ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (hermiteLp n) f = ∫ x, (hermiteFunction n x : ℂ) * f x := by
  rw [L2.inner_def]
  have h := (memLp_hermiteFunction n).ofReal (K := ℂ)
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  change inner ℂ ((hermiteLp n : ℝ → ℂ) x) (f x) = _
  rw [show (hermiteLp n : ℝ → ℂ) x = (hermiteFunction n x : ℂ) from hx, RCLike.inner_apply,
    Complex.conj_ofReal, mul_comm]

/-- **The expansion** `f = ∑ₙ aₙ φₙ` in `L²(ℝ)`, `aₙ = (2π)^{−1/2} ∫ φₙ f` (3). -/
theorem hasSum_hermiteGaussCoeff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => hermiteGaussCoeff f n • hermiteGaussFunctionLp n) f := by
  refine (hermiteHilbertBasis.hasSum_repr f).congr_fun fun n => ?_
  rw [HilbertBasis.repr_apply_apply, coe_hermiteHilbertBasis, normalizedHermiteLp, inner_smul_left,
    Complex.conj_ofReal, smul_smul, hermiteGaussCoeff, hermiteGaussFunctionLp, smul_smul, inner_hermiteLp_eq_integral]
  have e : ∀ x, (hermiteGaussFunction n x : ℂ) * f x = (hermiteGaussConst n : ℂ) * ((hermiteFunction n x : ℂ) * f x) := by
    intro x; simp only [hermiteGaussFunction]; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  have h1 := hermiteGaussConst_sq n
  have h2 : (√(√Real.pi * 2 ^ n * n.factorial))⁻¹ * (√(√Real.pi * 2 ^ n * n.factorial))⁻¹ =
      (√(2 * Real.pi))⁻¹ * (hermiteGaussConst n * hermiteGaussConst n) := by
    rw [← sq, ← sq, h1, inv_pow, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num)]
    field_simp
  have h2' : (((√(√Real.pi * 2 ^ n * n.factorial))⁻¹ : ℝ) : ℂ) * (((√(√Real.pi * 2 ^ n * n.factorial))⁻¹ : ℝ) : ℂ) =
      (((√(2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((hermiteGaussConst n : ℂ) * (hermiteGaussConst n : ℂ)) := by
    exact_mod_cast h2
  linear_combination (-(∫ (a : ℝ), (hermiteFunction n a : ℂ) * f a)) * h2'

/-- **(4)**: `𝓕^a f = ∑ₙ aₙ e^{−inα} φₙ` in `L²(ℝ)`. -/
theorem hasSum_fractionalFourier_hermiteGauss (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => (hermiteGaussCoeff f n * Complex.exp (-(Complex.I * n * α))) • hermiteGaussFunctionLp n)
      (fractionalFourier α f) := by
  refine ((hasSum_hermiteGaussCoeff f).mapL (fractionalFourier α)).congr_fun fun n => ?_
  rw [map_smul, fractionalFourier_hermiteGaussFunctionLp, smul_smul]

/-- The normalized Hermite functions `hₙ/‖hₙ‖`, `‖hₙ‖² = √π 2ⁿ n!`. -/
noncomputable def normalizedHermiteFunction (n : ℕ) (x : ℝ) : ℝ :=
  (√(√Real.pi * 2 ^ n * n.factorial))⁻¹ * hermiteFunction n x

theorem abs_normalizedHermiteFunction_le (n : ℕ) (x : ℝ) : |normalizedHermiteFunction n x| ≤ √(n + 2) := by
  have h := abs_hermiteFunction_le n x
  have hp : 0 < √(√Real.pi * 2 ^ n * n.factorial) := Real.sqrt_pos.2 (by positivity)
  rw [normalizedHermiteFunction, abs_mul, abs_of_pos (inv_pos.2 hp), inv_mul_le_iff₀ hp]
  linarith [h]

/-- **Mehler's formula, pointwise**, `|w| < 1`: `∑ₙ wⁿ ĥₙ(ξ) ĥₙ(x) = K_w(ξ, x)` for all `ξ`, `x`,
`ĥₙ = hₙ/‖hₙ‖`. -/
theorem hasSum_normalizedHermiteFunction_mehler {w : ℂ} (hw : ‖w‖ < 1) (ξ x : ℝ) :
    HasSum (fun n => w ^ n * ((normalizedHermiteFunction n ξ * normalizedHermiteFunction n x : ℝ) : ℂ))
      (complexMehlerKernel ℝ w ξ x) := by
  have hw2 : w ^ 2 ≠ 1 := fun h => one_sub_sq_ne_zero_of_norm_lt hw (by rw [h, sub_self])
  set F : ℕ → ℝ → ℂ := fun n z => w ^ n * ((normalizedHermiteFunction n x * normalizedHermiteFunction n z : ℝ) : ℂ)
  have hterm : ∀ n z, ‖F n z‖ ≤ ‖w‖ ^ n * (n + 2) := by
    intro n z
    simp only [F, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 := abs_normalizedHermiteFunction_le n x
    have h2 := abs_normalizedHermiteFunction_le n z
    have h3 : √((n : ℝ) + 2) * √((n : ℝ) + 2) = n + 2 := Real.mul_self_sqrt (by positivity)
    gcongr
    calc |normalizedHermiteFunction n x| * |normalizedHermiteFunction n z| ≤ √((n : ℝ) + 2) * √((n : ℝ) + 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = n + 2 := h3
  have hu : Summable fun n : ℕ => ‖w‖ ^ n * ((n : ℝ) + 2) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖w‖) (by simpa using hw)
    have h2 := summable_geometric_of_lt_one (norm_nonneg w) hw
    refine ((h1.add (h2.mul_left 2))).congr fun n => ?_
    simp; ring
  have hsumm : ∀ z, Summable fun n => F n z := fun z => Summable.of_norm_bounded hu fun n => hterm n z
  have hcont : Continuous fun z => ∑' n, F n z := by
    refine continuous_tsum (fun n => ?_) hu fun n z => hterm n z
    simp only [F, normalizedHermiteFunction]
    have := contDiff_hermiteFunction n
    fun_prop
  have hK : Continuous fun z => complexMehlerKernel ℝ w z x • (1 : ℂ) :=
    ((continuous_complexMehlerKernel w).comp (Continuous.prodMk continuous_id continuous_const)).smul
      continuous_const
  set k := (memLp_complexMehlerKernel_smul (V := ℝ) hw x (1 : ℂ)).toLp _
  have hH := hermiteHilbertBasis.hasSum_repr k
  set N : ℕ → ℝ := fun n => (√(√Real.pi * 2 ^ n * n.factorial))⁻¹
  have hcoef : ∀ n, hermiteHilbertBasis.repr k n = w ^ n * ((N n * hermiteFunction n x : ℝ) : ℂ) := by
    intro n
    rw [HilbertBasis.repr_apply_apply, coe_hermiteHilbertBasis, normalizedHermiteLp, inner_smul_left,
      Complex.conj_ofReal, inner_hermiteLp_eq_integral]
    have e : (∫ z, (hermiteFunction n z : ℂ) * (k : ℝ → ℂ) z) =
        ∫ z, complexMehlerKernel ℝ w x z * (hermiteFunction n z : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_complexMehlerKernel_smul (V := ℝ) hw x (1 : ℂ)).coeFn_toLp] with z hz
      rw [hz, smul_eq_mul, mul_one, complexMehlerKernel_comm, mul_comm]
    rw [e, integral_complexMehlerKernel_hermiteFunction hw.le hw2]
    simp only [N]
    push_cast; ring
  have hcoe : ∀ n, ((hermiteHilbertBasis.repr k n • hermiteHilbertBasis n : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      F n := by
    intro n
    rw [hcoef, coe_hermiteHilbertBasis, normalizedHermiteLp]
    have h := (memLp_hermiteFunction n).ofReal (K := ℂ)
    filter_upwards [Lp.coeFn_smul (w ^ n * ((N n * hermiteFunction n x : ℝ) : ℂ))
      ((((√(√Real.pi * 2 ^ n * n.factorial))⁻¹ : ℝ) : ℂ) • hermiteLp n),
      Lp.coeFn_smul (((√(√Real.pi * 2 ^ n * n.factorial))⁻¹ : ℝ) : ℂ) (hermiteLp n), h.coeFn_toLp] with z h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply, show (hermiteLp n : ℝ → ℂ) z = (hermiteFunction n z : ℂ) from h3]
    simp only [F, N, normalizedHermiteFunction, smul_eq_mul]
    push_cast; ring
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hH.tendsto_sum_nat).exists_seq_tendsto_ae
  have hall : ∀ᵐ z ∂(volume : Measure ℝ), ∀ M,
      ((∑ n ∈ Finset.range M, hermiteHilbertBasis.repr k n • hermiteHilbertBasis n : Lp ℂ 2 volume) :
        ℝ → ℂ) z = ∑ n ∈ Finset.range M, F n z := by
    filter_upwards [ae_all_iff.2 fun M => Lp.coeFn_fun_finsetSum (Finset.range M)
      (fun n => hermiteHilbertBasis.repr k n • hermiteHilbertBasis n), ae_all_iff.2 hcoe] with z h1 h2 M
    rw [h1 M]
    exact Finset.sum_congr rfl fun n _ => h2 n
  have heq : (fun z => ∑' n, F n z) =ᵐ[volume] fun z => complexMehlerKernel ℝ w z x • (1 : ℂ) := by
    filter_upwards [hae, hall, (memLp_complexMehlerKernel_smul (V := ℝ) hw x (1 : ℂ)).coeFn_toLp]
      with z h1 h2 h3
    simp only [h2] at h1
    rw [← h3]
    exact tendsto_nhds_unique (((hsumm z).hasSum.tendsto_sum_nat).comp hns.tendsto_atTop) h1
  have := congrFun ((Continuous.ae_eq_iff_eq volume hcont hK).1 heq) ξ
  simp only [smul_eq_mul, mul_one] at this
  rw [← this]
  refine (hsumm ξ).hasSum.congr_fun fun n => ?_
  simp only [F]; ring_nf

/-! ## The kernel for `0 < |α| < π` -/

/-- `(r e^{iθ})^{−1/2} = r^{−1/2} e^{−iθ/2}` for `r > 0`, `|θ| < π`. -/
theorem cpow_neg_half_mul_exp {r θ : ℝ} (hr : 0 < r) (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ (-(1 / 2 : ℂ)) =
      (((√r)⁻¹ : ℝ) : ℂ) * Complex.exp (-(θ / 2 * Complex.I)) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)),
    Complex.log_ofReal_mul hr (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using hθ1) (by simpa using hθ2), add_mul, Complex.exp_add]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le, Complex.ofReal_cpow hr.le, Complex.cpow_def_of_ne_zero
      (by exact_mod_cast hr.ne'), Complex.ofReal_log hr.le]
    push_cast; ring_nf
  · congr 1; ring

/-- **The kernel for `0 < |α| < π`**: `K_{e^{−iα}}(ξ, x) = e^{−(i/2)(π α̂/2 − α)} e^{(i/2) ξ² cot α}
(2π|sin α|)^{−1/2} e^{−ixξ/sin α + (i/2) x² cot α}`, `α̂ = sgn(sin α)`. -/
theorem complexMehlerKernel_exp_neg_I {α : ℝ} (h0 : 0 < |α|) (h1 : |α| < Real.pi) (ξ x : ℝ) :
    complexMehlerKernel ℝ (Complex.exp (-(Complex.I * α))) ξ x =
      Complex.exp (-(Complex.I / 2 * (Real.pi / 2 * ((SignType.sign (Real.sin α) : SignType) : ℝ) - α))) *
        Complex.exp (Complex.I / 2 * ξ ^ 2 * Real.cot α) / ((√(2 * Real.pi * |Real.sin α|) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (x * ξ / Real.sin α)) + Complex.I / 2 * x ^ 2 * Real.cot α) := by
  set s := Real.sin α with hsdef
  set c := Real.cos α with hcdef
  have hαlo : -Real.pi < α := by linarith [neg_abs_le α]
  have hαhi : α < Real.pi := lt_of_le_of_lt (le_abs_self α) h1
  have hα0 : α ≠ 0 := abs_pos.1 h0
  have hs : s ≠ 0 := fun h => hα0 ((Real.sin_eq_zero_iff_of_lt_of_lt hαlo hαhi).1 h)
  have hsc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq α
  set w := Complex.exp (-(Complex.I * α)) with hwdef
  have hw : w = c - s * Complex.I := by
    rw [hwdef, show -(Complex.I * α) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, ← hsdef, ← hcdef]
    push_cast; ring
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have h1w : 1 - w ^ 2 = 2 * s * (Complex.I * w) := by
    rw [hw]; linear_combination (-1 : ℂ) * hsc + (s : ℂ) ^ 2 * Complex.I_sq
  have hne : 1 - w ^ 2 ≠ 0 := by
    rw [h1w]; exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast hs))
      (mul_ne_zero Complex.I_ne_zero hw0)
  -- the constant
  set σ : ℝ := ((SignType.sign s : SignType) : ℝ)
  set θ : ℝ := Real.pi / 2 * σ - α
  have hσs : s = σ * |s| := by
    rcases lt_or_gt_of_ne hs with h | h
    · simp [σ, sign_neg h, abs_of_neg h]
    · simp [σ, sign_pos h, abs_of_pos h]
  have hθ : -Real.pi < θ ∧ θ ≤ Real.pi := by
    rcases lt_or_gt_of_ne hs with h | h
    · have hα : α < 0 := by
        by_contra hc; push Not at hc
        exact absurd h (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi hc hαhi.le))
      simp only [θ, σ, sign_neg h, SignType.coe_neg_one]
      constructor <;> nlinarith [Real.pi_pos]
    · have hα : 0 < α := by
        by_contra hc; push Not at hc
        exact absurd h (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le hc hαlo.le))
      simp only [θ, σ, sign_pos h, SignType.coe_one]
      constructor <;> nlinarith [Real.pi_pos]
  have hexpθ : ((σ : ℝ) : ℂ) * (Complex.I * w) = Complex.exp (θ * Complex.I) := by
    rw [show (θ : ℂ) * Complex.I = (Real.pi / 2 * σ : ℝ) * Complex.I + -(Complex.I * α) by
      simp only [θ]; push_cast; ring, Complex.exp_add, ← hwdef]
    rcases lt_or_gt_of_ne hs with h | h
    · simp only [σ, sign_neg h, SignType.coe_neg_one]
      rw [show ((Real.pi / 2 * -1 : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      push_cast; ring
    · simp only [σ, sign_pos h, SignType.coe_one]
      rw [show ((Real.pi / 2 * 1 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
      push_cast; ring
  have habs : 0 < 2 * Real.pi * |s| := by positivity
  have hπ : (Real.pi : ℂ) * (1 - w ^ 2) = ((2 * Real.pi * |s| : ℝ) : ℂ) * Complex.exp (θ * Complex.I) := by
    have hσs' : (s : ℂ) = (σ : ℂ) * ((|s| : ℝ) : ℂ) := by exact_mod_cast hσs
    rw [← hexpθ, h1w, hσs']; push_cast; ring
  have hc : mehlerConst ℝ w = (((√(2 * Real.pi * |s|))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(Complex.I / 2 * (Real.pi / 2 * σ - α))) := by
    rw [mehlerConst, Module.finrank_self, hπ, show (-((1 : ℕ) : ℂ) / 2) = -(1 / 2 : ℂ) by push_cast; ring,
      cpow_neg_half_mul_exp habs hθ.1 hθ.2]
    congr 2; simp only [θ]; push_cast; ring
  have hex : (2 * ((⟪x, ξ⟫ : ℝ) : ℂ) * w - ((‖x‖ ^ 2 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2) -
      ((‖x‖ ^ 2 + ‖ξ‖ ^ 2 : ℝ) : ℂ) / 2 =
      Complex.I / 2 * ξ ^ 2 * Real.cot α + (-(Complex.I * (x * ξ / Real.sin α)) +
        Complex.I / 2 * x ^ 2 * Real.cot α) := by
    rw [Real.cot_eq_cos_div_sin, ← hsdef, ← hcdef, h1w]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    push_cast
    field_simp
    rw [hw]
    ring_nf
    rw [Complex.I_sq]
    ring_nf
  rw [complexMehlerKernel, hc, hex, Complex.exp_add, ← hsdef]
  push_cast
  ring

/-! ## The physicists' Hermite polynomials -/

open Polynomial in
/-- `Heₙ″ − X Heₙ′ + n Heₙ = 0`. -/
theorem hermite_ode (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + (n : ℤ[X]) * hermite n = 0 := by
  rcases n with _ | k
  · simp
  · rw [derivative_hermite_succ, derivative_mul, derivative_natCast, zero_mul, zero_add,
      hermite_succ k]
    push_cast; ring

open Polynomial in
theorem hasDerivAt_physHermite (n : ℕ) (x : ℝ) :
    HasDerivAt (physHermite n) (√2 ^ n * (aeval (√2 * x) (derivative (hermite n)) * √2)) x := by
  have hl : HasDerivAt (fun x : ℝ => √2 * x) √2 x := by simpa using (hasDerivAt_id x).const_mul √2
  have h := ((hermite n).hasDerivAt_aeval (√2 * x)).comp x hl
  exact h.const_mul (√2 ^ n)

open Polynomial in
/-- **The Hermite differential equation** `Hₙ″ − 2x Hₙ′ + 2n Hₙ = 0`. -/
theorem physHermite_ode (n : ℕ) (x : ℝ) :
    deriv (deriv (physHermite n)) x - 2 * x * deriv (physHermite n) x + 2 * n * physHermite n x = 0 := by
  have hd : deriv (physHermite n) = fun x => √2 ^ n * (aeval (√2 * x) (derivative (hermite n)) * √2) :=
    funext fun x => (hasDerivAt_physHermite n x).deriv
  have h2 : HasDerivAt (fun x => √2 ^ n * (aeval (√2 * x) (derivative (hermite n)) * √2))
      (√2 ^ n * (aeval (√2 * x) (derivative (derivative (hermite n))) * √2 * √2)) x := by
    have hl : HasDerivAt (fun x : ℝ => √2 * x) √2 x := by simpa using (hasDerivAt_id x).const_mul √2
    have h := ((derivative (hermite n)).hasDerivAt_aeval (√2 * x)).comp x hl
    exact (h.mul_const √2).const_mul (√2 ^ n)
  rw [hd, h2.deriv, physHermite]
  have hp := congrArg (aeval (√2 * x)) (hermite_ode n)
  simp only [map_sub, map_add, map_mul, aeval_X, map_natCast, map_zero] at hp
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  linear_combination (2 * √2 ^ n) * hp + (√2 ^ n * aeval (√2 * x) (derivative (derivative (hermite n)))) * hs

/-- **The recurrence** `Hₙ₊₁ + 2n Hₙ₋₁ − 2x Hₙ = 0`. -/
theorem physHermite_recurrence (n : ℕ) (x : ℝ) :
    physHermite (n + 2) x + 2 * (n + 1) * physHermite n x - 2 * x * physHermite (n + 1) x = 0 := by
  have h := hermiteFunction_add_two n x
  simp only [← physHermite_mul_exp] at h
  have he : Real.exp (-(x ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  apply mul_right_cancel₀ he
  linear_combination h

/-! ## The oscillator `𝓗 = −½(d²/dx² − x² + 1)` -/

/-- **`𝓗 = −½(d²/dx² − x² + 1)`** on functions of one real variable. -/
noncomputable def halfOscillator (f : ℝ → ℝ) (x : ℝ) : ℝ := -(1 / 2) * (deriv (deriv f) x - x ^ 2 * f x + f x)

/-- **`𝓗 hₙ = n hₙ`**. -/
theorem halfOscillator_hermiteFunction (n : ℕ) :
    halfOscillator (hermiteFunction n) = (n : ℝ) • hermiteFunction n := by
  funext x
  have h := hermiteFunction_harmonicOscillator n x
  simp only [halfOscillator, Pi.smul_apply, smul_eq_mul]
  linarith

theorem halfOscillator_smul (c : ℝ) (f : ℝ → ℝ) : halfOscillator (c • f) = c • halfOscillator f := by
  funext x
  have h1 : deriv (c • f) = fun y => c * deriv f y := by
    rw [show c • f = fun y => c * f y from rfl, deriv_const_mul_field']
  have h2 : deriv (fun y => c * deriv f y) = fun y => c * deriv (deriv f) y := deriv_const_mul_field' c
  simp only [halfOscillator, h1, h2, Pi.smul_apply, smul_eq_mul]
  ring

theorem halfOscillator_iterate_hermiteFunction (n j : ℕ) :
    halfOscillator^[j] (hermiteFunction n) = ((n : ℝ) ^ j) • hermiteFunction n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, halfOscillator_smul, halfOscillator_hermiteFunction, smul_smul,
      pow_succ]

/-- **`𝓕^a = exp(−iα𝓗)`** on the Hermite functions: the operator exponential as the power series
`∑ⱼ (−iα)ʲ/j! 𝓗ʲ hₙ = e^{−inα} hₙ`, pointwise. -/
theorem hasSum_exp_halfOscillator_hermiteFunction (α : ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => ((-(Complex.I * α)) ^ j / j.factorial) * ((halfOscillator^[j] (hermiteFunction n) x : ℝ) : ℂ))
      (Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-(Complex.I * n * α))
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine (h.mul_right (hermiteFunction n x : ℂ)).congr_fun fun j => ?_
  rw [halfOscillator_iterate_hermiteFunction, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Differentiating `exp(−iα𝓗) hₙ = e^{−inα} hₙ` at `α = 0` gives `𝓗`: `d/dα (e^{−inα} hₙ)|₀ = −i 𝓗hₙ`. -/
theorem hasDerivAt_exp_hermiteFunction (n : ℕ) (x : ℝ) :
    HasDerivAt (fun α : ℝ => Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ))
      (-(Complex.I * ((halfOscillator (hermiteFunction n) x : ℝ) : ℂ))) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-(Complex.I * n))
  have := (h.cexp).mul_const (hermiteFunction n x : ℂ)
  have e : (fun α : ℝ => Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ)) =
      fun α : ℝ => Complex.exp (-(Complex.I * n) * ((id α : ℝ) : ℂ)) * (hermiteFunction n x : ℂ) := by
    funext α; simp only [id]; ring_nf
  rw [e]
  rw [halfOscillator_hermiteFunction, Pi.smul_apply, smul_eq_mul]
  convert this using 1
  simp; ring

/-- **(3)**: `aₙ = (2ⁿ n! π √2)^{−1/2} ∫ Hₙ(x) e^{−x²/2} f(x) dx`. -/
theorem hermiteGaussCoeff_eq (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    hermiteGaussCoeff f n = (((√(2 ^ n * n.factorial * Real.pi * √2))⁻¹ : ℝ) : ℂ) *
      ∫ x, ((physHermite n x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) * f x := by
  rw [hermiteGaussCoeff]
  have e : ∀ x, (hermiteGaussFunction n x : ℂ) * f x =
      (hermiteGaussConst n : ℂ) * (((physHermite n x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) * f x) := by
    intro x; rw [hermiteGaussFunction, physHermite_mul_exp]; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [hermiteGaussConst, Real.sqrt_mul (by positivity) (√2), Real.sqrt_mul (by positivity) Real.pi,
    Real.sqrt_mul (by norm_num) Real.pi]
  have h4 : √(√2) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : √2 = (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add two_pos, Real.sqrt_eq_rpow]; norm_num
  rw [h4, h2]
  have : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) := by positivity
  have : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have : (0 : ℝ) < √(2 ^ n * n.factorial) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- **Mehler's formula**, `|w| < 1`: `∑ₙ wⁿ Hₙ(ξ) Hₙ(x)/(2ⁿ n! √π) =
exp((2xξw − w²(ξ² + x²))/(1 − w²))/√(π(1 − w²))`, pointwise. -/
theorem hasSum_physHermite_mehler {w : ℂ} (hw : ‖w‖ < 1) (ξ x : ℝ) :
    HasSum (fun n => w ^ n * (physHermite n ξ * physHermite n x : ℝ) / ((2 ^ n * n.factorial * √Real.pi : ℝ) : ℂ))
      (Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) /
        ((Real.pi : ℂ) * (1 - w ^ 2)) ^ (1 / 2 : ℂ)) := by
  have hne : 1 - w ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_norm_lt hw
  have h := (hasSum_normalizedHermiteFunction_mehler hw ξ x).mul_right
    ((Real.exp ((ξ ^ 2 + x ^ 2) / 2) : ℝ) : ℂ)
  convert h using 1
  · funext n
    simp only [normalizedHermiteFunction, ← physHermite_mul_exp]
    have hN : (√(√Real.pi * 2 ^ n * n.factorial))⁻¹ * (√(√Real.pi * 2 ^ n * n.factorial))⁻¹ =
        (2 ^ n * n.factorial * √Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]; ring_nf
    have hE : Real.exp (-(ξ ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) * Real.exp ((ξ ^ 2 + x ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    have hN' : (2 ^ n * (n.factorial : ℝ) * √Real.pi) ≠ 0 := by positivity
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← hN]
    push_cast
    have hE' : Complex.exp (-(ξ : ℂ) ^ 2 / 2) * Complex.exp (-(x : ℂ) ^ 2 / 2) *
        Complex.exp (((ξ : ℂ) ^ 2 + (x : ℂ) ^ 2) / 2) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf; simp
    simp only [Complex.ofReal_exp] at *
    linear_combination (-(w ^ n * (physHermite n ξ : ℂ) * (physHermite n x : ℂ) *
      ((√(√Real.pi * 2 ^ n * n.factorial) : ℂ))⁻¹ ^ 2)) * hE'
  · rw [complexMehlerKernel, mehlerConst, Module.finrank_self, Complex.ofReal_exp]
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    rw [div_eq_mul_inv, ← Complex.cpow_neg, mul_comm (Complex.exp _),
      show (-(1 / 2 : ℂ)) = (-((1 : ℕ) : ℂ) / 2) by push_cast; ring]
    refine congrArg₂ (· * ·) rfl (congrArg Complex.exp ?_)
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    push_cast; ring

theorem exp_neg_I_mul_sq_ne_one {α : ℝ} (h0 : 0 < |α|) (h1 : |α| < Real.pi) :
    Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1 := by
  intro h
  have hαlo : -Real.pi < α := by linarith [neg_abs_le α]
  have hαhi : α < Real.pi := lt_of_le_of_lt (le_abs_self α) h1
  have hs : Real.sin α ≠ 0 := fun hs => (abs_pos.1 h0) ((Real.sin_eq_zero_iff_of_lt_of_lt hαlo hαhi).1 hs)
  rw [← Complex.exp_nat_mul] at h
  have h2 := congrArg Complex.im h
  rw [show ((2 : ℕ) : ℂ) * -(Complex.I * α) = ((-2 * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h2
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_add, Complex.one_im] at h2
  rw [show -2 * α = -(2 * α) by ring, Real.sin_neg, Real.sin_two_mul] at h2
  have hc : Real.cos α = 0 := by
    have : Real.sin α * Real.cos α = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hs
  have h3 := congrArg Complex.re h
  rw [show ((2 : ℕ) : ℂ) * -(Complex.I * α) = ((-2 * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h3
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, Complex.one_re, zero_mul] at h3
  rw [show -2 * α = -(2 * α) by ring, Real.cos_neg, Real.cos_two_mul, hc] at h3
  norm_num at h3

/-- **(5) for `0 < |α| < π`**: `𝓕^a f(ξ) = e^{−(i/2)(π α̂/2 − α)} e^{(i/2) ξ² cot α} (2π|sin α|)^{−1/2}
∫ e^{−ixξ/sin α + (i/2) x² cot α} f(x) dx` for almost every `ξ`, `f ∈ L¹ ∩ L²`. -/
theorem fractionalFourier_ae_eq_chirp {α : ℝ} (h0 : 0 < |α|) (h1 : |α| < Real.pi) {f : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
      Complex.exp (-(Complex.I / 2 * (Real.pi / 2 * ((SignType.sign (Real.sin α) : SignType) : ℝ) - α))) *
        Complex.exp (Complex.I / 2 * ξ ^ 2 * Real.cot α) / ((√(2 * Real.pi * |Real.sin α|) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-(Complex.I * (x * ξ / Real.sin α)) + Complex.I / 2 * x ^ 2 * Real.cot α) * f x := by
  filter_upwards [fractionalFourier_ae_eq α (exp_neg_I_mul_sq_ne_one h0 h1) hf1 hf2] with ξ h
  rw [h, complexMehlerTransform, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [complexMehlerKernel_exp_neg_I h0 h1]
  ring

/-- **Mehler's formula at `|w| = 1` as a kernel identity**: for `f, g ∈ L¹ ∩ L²(ℝ)` and
`e^{−2iα} ≠ 1`, `∑ₙ e^{−inα} ⟪g, ĥₙ⟫ ⟪ĥₙ, f⟫ = ∫ ḡ(ξ) ∫ K_{e^{−iα}}(ξ, x) f(x) dx dξ`. -/
theorem hasSum_fractionalFourier_inner (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f g : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    HasSum (fun n : ℕ => Complex.exp (-(Complex.I * n * α)) *
        (inner ℂ (hg2.toLp g) (hermiteHilbertBasis n) * inner ℂ (hermiteHilbertBasis n) (hf2.toLp f)))
      (∫ ξ, (starRingEnd ℂ) (g ξ) * complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f ξ) := by
  have h := hermiteHilbertBasis.hasSum_inner_mul_inner (hg2.toLp g) (fractionalFourier α (hf2.toLp f))
  have hv : ∀ n, inner ℂ (hermiteHilbertBasis n) (fractionalFourier α (hf2.toLp f)) =
      Complex.exp (-(Complex.I * n * α)) * inner ℂ (hermiteHilbertBasis n) (hf2.toLp f) := by
    intro n
    have hmem : hermiteHilbertBasis n ∈ hermiteLineC n := by
      rw [coe_hermiteHilbertBasis, normalizedHermiteLp]
      exact Submodule.smul_mem _ _ (hermiteLp_mem_hermiteLineC n)
    rw [fractionalFourier, inner_complexMehlerMultiplier_of_mem _ _ _ hmem, id, ← Complex.exp_nat_mul]
    congr 2; ring
  have hlim : inner ℂ (hg2.toLp g) (fractionalFourier α (hf2.toLp f)) =
      ∫ ξ, (starRingEnd ℂ) (g ξ) * complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, fractionalFourier_ae_eq α hα hf1 hf2] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  rw [← hlim]
  refine h.congr_fun fun n => ?_
  rw [hv]; ring

/-! ## The tensorial fractional Fourier transform on `ℝᵐ` -/

/-- **The `m`-dimensional fractional Fourier transform** `𝓕^{a₁,…,aₘ}` by tensor products, with the
kernel `K_{a₁}(ξ₁, x₁) ⋯ K_{aₘ}(ξₘ, xₘ)`, `K_a(ξ, x) = K_{e^{−iα}}(ξ, x)`, `α = aπ/2`. -/
def tensorFractionalFourier {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → E) (ξ : EuclideanSpace ℝ (Fin m)) : E :=
  ∫ x, (∏ j, complexMehlerKernel ℝ (Complex.exp (-(Complex.I * α j))) (ξ j) (x j)) • f x

/-- `𝓕^{a,…,a}` is Mehler's integral operator `S_{e^{−iα}}` on `ℝᵐ`. -/
theorem tensorFractionalFourier_const {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α : ℝ) (f : EuclideanSpace ℝ (Fin m) → E) (ξ : EuclideanSpace ℝ (Fin m)) :
    tensorFractionalFourier (fun _ => α) f ξ =
      complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f ξ := by
  simp only [tensorFractionalFourier, complexMehlerTransform, prod_complexMehlerKernel]

/-- **The Gaussian is an eigenfunction of the Fourier transform**:
`(2π)^{−d/2} ∫ e^{−i⟨x, y⟩} e^{−|x|²/2} dx = e^{−|y|²/2}`, Mehler's kernel at `w = −i`. -/
theorem unitaryFourierIntegral_gaussian {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (y : V) :
    unitaryFourierIntegral (fun x : V => ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) y =
      ((Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) := by
  have hw : ‖-Complex.I‖ ≤ 1 := by simp
  have hw2 : (-Complex.I) ^ 2 ≠ 1 := by rw [neg_sq, Complex.I_sq]; norm_num
  rw [← integral_complexMehlerKernel_mul_gaussian hw hw2 y, unitaryFourierIntegral, ← integral_smul]
  congr 1; funext x
  rw [complexMehlerKernel_neg_I, ← Complex.coe_smul, smul_eq_mul, smul_eq_mul, real_inner_comm]
  ring

/-- **The kernel of (5) in the source's form**: `K_w(ξ, x) = (√π √(1 − w²))^{−1}
exp((2xξw − w²(ξ² + x²))/(1 − w²)) exp(−(ξ² + x²)/2)`. -/
theorem complexMehlerKernel_real_eq {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) (ξ x : ℝ) :
    complexMehlerKernel ℝ w ξ x = (((√Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) *
        Complex.exp (-(ξ ^ 2 + x ^ 2) / 2) := by
  rw [complexMehlerKernel, mehlerConst_eq_inv_pow hw, Module.finrank_self, pow_one, mul_assoc]
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  push_cast; ring

end ClassicalAnalysis
