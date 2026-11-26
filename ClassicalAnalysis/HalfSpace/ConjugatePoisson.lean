/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PaleyWiener
public import ClassicalAnalysis.HalfSpace.PoissonKernel
public import ClassicalAnalysis.Fourier.FourierMultiplierL2

/-!
# The conjugate Poisson kernels of the upper half space

The conjugate Poisson kernels of `ℝⁿ × (0, ∞)`,
`Q⁽ʲ⁾_z(x) = c_n xⱼ/(z² + |x|²)^{(n+1)/2}`, `c_n = Γ((n + 1)/2)/π^{(n+1)/2}`
(`halfSpaceConjPoisson`), the companions of the Poisson kernel `P_z = c_n z/(z² + |x|²)^{(n+1)/2}`
(`halfSpacePoisson`), with mathlib's normalization `𝓕⁻ g(x) = ∫ e^{2πi⟨ξ, x⟩} g(ξ) dξ`:

* `fourierInv_rieszCoordSymbol_mul_expC` — **the Fourier transform of the conjugate Poisson kernel**,
  `𝓕⁻(−iξⱼ/|ξ| e^{−2π|ξ|z})(x) = Q⁽ʲ⁾_z(x)` for `z > 0`, `−iξⱼ/|ξ|` the symbol of the Riesz
  transform `Rⱼ` (`rieszL2Symbol`);
* `memLp_halfSpaceConjPoisson` — `Q⁽ʲ⁾_z ∈ L²` for `z > 0`;
* `halfSpaceExt_smul_eq_integral` — **a kernel representation of the extension**: if
  `𝓕⁻(s e^{−2π|ξ|z}) = K` pointwise, `|s| ≤ 1`, `K ∈ L²` real, then for `G ∈ L²`,
  `𝓕⁻(e^{−2π|ξ|z} s G)(x) = ∫ K(x − y) (𝓕⁻ G)(y) dy`, by Plancherel's theorem against
  `e^{−2πi⟨ξ, x⟩} s̄ e^{−2π|ξ|z} e`; for `s = 1` it is `halfSpaceExt_eq_integral_poisson`;
* `halfSpaceExt_rieszCoordSymbol_smul_eq_integral` — **the conjugate Poisson integral is the Poisson
  integral of the Riesz transform**: `∫ Q⁽ʲ⁾_z(x − y) g(y) dy = P_z ∗ (Rⱼ g)(x)` for `g ∈ L²`, read
  through the extension `𝓕⁻(e^{−2π|ξ|z} (−iξⱼ/|ξ|) 𝓕g)`.

## The argument

`q(t) = 𝓕⁻(−iξⱼ/|ξ| e^{−2π|ξ|t})(x)` and `Q⁽ʲ⁾_t(x)` have the same derivative in `t`: the first is
`𝓕⁻(2πiξⱼ e^{−2π|ξ|t})(x)`, by differentiating the extension (`fderiv_halfSpaceExt`), and this is
`∂ⱼP_t(x)`, by differentiating the Poisson extension in `xⱼ` (`fourierInv_exp_neg_norm`); and
`∂_tQ⁽ʲ⁾_t = ∂ⱼP_t` by calculus (the Cauchy–Riemann equations of the pair). Both tend to `0` as
`t → ∞`, so they are equal.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Real Set Filter Topology
open scoped ComplexConjugate

namespace ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The conjugate Poisson kernel** `Q⁽ʲ⁾_z(x) = c_n xⱼ/(z² + |x|²)^{(n+1)/2}` of the upper half
space, `c_n = Γ((n + 1)/2)/π^{(n+1)/2}` as for `halfSpacePoisson`. -/
def halfSpaceConjPoisson (n : ℕ) (j : Fin n) (z : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * x j /
    (z ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2)

/-- `Q⁽ʲ⁾_z(x) = (xⱼ/z) P_z(x)`. -/
theorem halfSpaceConjPoisson_eq_mul {z : ℝ} (hz : z ≠ 0) (j : Fin n) (x : 𝔼) :
    halfSpaceConjPoisson n j z x = x j / z * halfSpacePoisson n z x := by
  simp only [halfSpaceConjPoisson, halfSpacePoisson]
  field_simp

/-- The Riesz symbol of the `j`-th coordinate direction. -/
abbrev rieszCoordSymbol (j : Fin n) : 𝔼 → ℂ :=
  rieszL2Symbol 𝔼 (EuclideanSpace.single j 1)

theorem rieszCoordSymbol_apply (j : Fin n) (ξ : 𝔼) :
    rieszCoordSymbol j ξ = -Complex.I * ((ξ j / ‖ξ‖ : ℝ) : ℂ) := by
  simp [rieszCoordSymbol, rieszL2Symbol, EuclideanSpace.inner_single_right]

theorem rieszCoordSymbol_mul_norm (j : Fin n) (ξ : 𝔼) :
    rieszCoordSymbol j ξ * (‖ξ‖ : ℂ) = -Complex.I * (ξ j : ℂ) := by
  rw [rieszCoordSymbol_apply]
  rcases eq_or_ne ξ 0 with rfl | h0
  · simp
  have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
  push_cast
  field_simp

theorem norm_rieszCoordSymbol_le (j : Fin n) (ξ : 𝔼) : ‖rieszCoordSymbol j ξ‖ ≤ 1 := by
  have h := norm_rieszL2Symbol_le (V := 𝔼) (EuclideanSpace.single j 1) ξ
  simpa using h

theorem measurable_rieszCoordSymbol (j : Fin n) : Measurable (rieszCoordSymbol (n := n) j) :=
  measurable_rieszL2Symbol _

/-- The factor `e^{−2π|ξ|t}` as a complex number. -/
abbrev expC (t : ℝ) (ξ : 𝔼) : ℂ := ((rexp (-(2 * π * ‖ξ‖ * t)) : ℝ) : ℂ)

theorem expC_mul_expC (t s : ℝ) (ξ : 𝔼) : expC t ξ * expC s ξ = expC (t + s) ξ := by
  simp only [expC, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem memLp_expC {z : ℝ} (hz : 0 < z) : MemLp (expC (n := n) z) 2 :=
  (memLp_exp_neg_norm hz).ofReal

theorem integrable_expC {z : ℝ} (hz : 0 < z) : Integrable (expC (n := n) z) :=
  (integrable_exp_neg_norm hz).ofReal

theorem memLp_rieszCoordSymbol_mul_expC (j : Fin n) {z : ℝ} (hz : 0 < z) :
    MemLp (fun ξ => rieszCoordSymbol j ξ * expC z ξ) 2 :=
  (memLp_expC hz).of_le ((measurable_rieszCoordSymbol j).aestronglyMeasurable.mul
    (memLp_expC hz).aestronglyMeasurable) (ae_of_all _ fun ξ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszCoordSymbol_le j ξ))

theorem integrable_rieszCoordSymbol_mul_expC (j : Fin n) {z : ℝ} (hz : 0 < z) :
    Integrable (fun ξ => rieszCoordSymbol j ξ * expC z ξ) :=
  (integrable_expC hz).mono ((measurable_rieszCoordSymbol j).aestronglyMeasurable.mul
    (integrable_expC hz).aestronglyMeasurable) (ae_of_all _ fun ξ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszCoordSymbol_le j ξ))

theorem fourierChar_mul_conj (a b : ℝ) :
    (𝐞 b : ℂ) * starRingEnd ℂ (𝐞 a : ℂ) = starRingEnd ℂ (𝐞 (a - b) : ℂ) := by
  simp only [Real.fourierChar_apply, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The extension of `G e^{−2π|ξ|s}` is the shifted one: `U(x, t) = 𝓕⁻(e^{−2π|ξ|(t + s)} G)(x)`. -/
theorem halfSpaceExt_mul_expC (G : 𝔼 → ℂ) (s : ℝ) (q : 𝔼 × ℝ) :
    halfSpaceExt (fun ξ => G ξ * expC s ξ) q = 𝓕⁻ (fun ξ => G ξ * expC (q.2 + s) ξ) q.1 := by
  simp only [halfSpaceExt]
  refine Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) q.1
  rw [← expC_mul_expC, Complex.real_smul]
  ring

/-- `P_z = c_n z (z² + |x|²)^{−(n+1)/2}`. -/
theorem halfSpacePoisson_eq_rpow (z : ℝ) (x : 𝔼) :
    halfSpacePoisson n z x = Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * z *
      (z ^ 2 + ‖x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
  rw [halfSpacePoisson, Real.rpow_neg (by positivity), div_eq_mul_inv]

theorem halfSpaceConjPoisson_eq_rpow (j : Fin n) (z : ℝ) (x : 𝔼) :
    halfSpaceConjPoisson n j z x =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * x j *
        (z ^ 2 + ‖x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
  rw [halfSpaceConjPoisson, Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- `∂_t Q⁽ʲ⁾_t(x) = −c_n (n + 1) t xⱼ (t² + |x|²)^{−(n+3)/2}`. -/
theorem hasDerivAt_halfSpaceConjPoisson (j : Fin n) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    HasDerivAt (fun t => halfSpaceConjPoisson n j t x)
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * x j *
        ((2 * t) * (-(((n : ℝ) + 1) / 2)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2) - 1))) t := by
  simp_rw [halfSpaceConjPoisson_eq_rpow]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ‖x‖ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (‖x‖ ^ 2)
  exact (h1.rpow_const (p := -(((n : ℝ) + 1) / 2)) (Or.inl (by positivity))).const_mul _

/-- `∂ⱼ P_t(x) = −c_n (n + 1) t xⱼ (t² + |x|²)^{−(n+3)/2}`, along `x + r eⱼ`. -/
theorem hasDerivAt_halfSpacePoisson_coord (j : Fin n) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    HasDerivAt (fun r : ℝ => halfSpacePoisson n t (x + r • EuclideanSpace.single j 1))
      (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t *
        ((2 * x j) * (-(((n : ℝ) + 1) / 2)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2) - 1))) 0 := by
  simp_rw [halfSpacePoisson_eq_rpow]
  have hv : HasDerivAt (fun r : ℝ => x + r • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have h1 : HasDerivAt (fun r : ℝ => t ^ 2 + ‖x + r • EuclideanSpace.single j (1 : ℝ)‖ ^ 2)
      (2 * x j) 0 := by
    have := hv.norm_sq.const_add (t ^ 2)
    simpa [EuclideanSpace.inner_single_right] using this
  have h2 := (h1.rpow_const (p := -(((n : ℝ) + 1) / 2)) (Or.inl (by positivity))).const_mul
    (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t)
  simpa using h2

/-- The derivative of `t ↦ 𝓕⁻(G e^{−2π|ξ|t})(x)` for `G` bounded, the extension of
`G e^{−2π|ξ|t/2}` shifted. -/
theorem hasDerivAt_fourierInv_mul_expC {G : 𝔼 → ℂ} (hGm : AEStronglyMeasurable G volume)
    (hG1 : ∀ ξ, ‖G ξ‖ ≤ 1) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    HasDerivAt (fun t => 𝓕⁻ (fun ξ => G ξ * expC t ξ) x)
      (𝓕⁻ (fun ξ => (-(2 * π * ‖ξ‖ : ℝ) : ℂ) * G ξ * expC t ξ) x) t := by
  set s₀ := t / 2
  have hs₀ : 0 < s₀ := half_pos ht
  set H : 𝔼 → ℂ := fun ξ => G ξ * expC s₀ ξ
  have hH : MemLp H 2 := (memLp_expC hs₀).of_le (hGm.mul (memLp_expC hs₀).aestronglyMeasurable)
    (ae_of_all _ fun ξ => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hG1 ξ))
  have hq : 0 < (x, t - s₀).2 := by change 0 < t - t / 2; linarith
  have hin : HasDerivAt (fun τ : ℝ => (x, τ - s₀)) ((0 : 𝔼), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).sub_const s₀)
  have hD' := (hasFDerivAt_halfSpaceExt hH.halfSpaceSymbol hq).differentiableAt.hasFDerivAt.comp_hasDerivAt
    t hin
  rw [fderiv_halfSpaceExt hH.halfSpaceSymbol hq] at hD'
  have he : (fun τ => 𝓕⁻ (fun ξ => G ξ * expC τ ξ) x) =ᶠ[𝓝 t]
      (halfSpaceExt H ∘ fun τ : ℝ => (x, τ - s₀)) := by
    filter_upwards with τ
    simp only [Function.comp_apply, H]
    rw [halfSpaceExt_mul_expC]
    exact Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => by congr 2; ring) x
  refine (hD'.congr_of_eventuallyEq he).congr_deriv
    (Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) x)
  simp only [H, smul_eq_mul, inner_zero_right, Complex.ofReal_zero, mul_zero, zero_sub, mul_one]
  rw [show expC t ξ = expC (t - s₀) ξ * expC s₀ ξ by rw [expC_mul_expC]; congr 1; ring]
  push_cast
  ring

/-- `𝓕⁻(2πiξⱼ e^{−2π|ξ|t})(x)` is `∂ⱼP_t(x)`. -/
theorem fourierInv_coord_mul_expC (j : Fin n) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    𝓕⁻ (fun ξ => (2 * π * Complex.I * (ξ j : ℂ)) * expC t ξ) x =
      ((Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * t *
        ((2 * x j) * (-(((n : ℝ) + 1) / 2)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2) - 1)) :
          ℝ) : ℂ) := by
  set s₀ := t / 2
  have hs₀ : 0 < s₀ := half_pos ht
  have hH : MemLp (expC (n := n) s₀) 2 := memLp_expC hs₀
  have hq : 0 < (x, t - s₀).2 := by change 0 < t - t / 2; linarith
  have hv : HasDerivAt (fun r : ℝ => x + r • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hin : HasDerivAt (fun r : ℝ => (x + r • EuclideanSpace.single j (1 : ℝ), t - s₀))
      (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) 0 := hv.prodMk (hasDerivAt_const _ _)
  have hq0 : (x, t - s₀) = (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ), t - s₀) := by simp
  have hD := (hasFDerivAt_halfSpaceExt hH.halfSpaceSymbol hq).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt_of_eq
    (0 : ℝ) hin hq0
  rw [fderiv_halfSpaceExt hH.halfSpaceSymbol hq] at hD
  have hP : (halfSpaceExt (expC s₀) ∘ fun r : ℝ => (x + r • EuclideanSpace.single j (1 : ℝ),
      t - s₀)) = fun r => ((halfSpacePoisson n t (x + r • EuclideanSpace.single j 1) : ℝ) : ℂ) := by
    funext r
    simp only [Function.comp_apply]
    have h1 := halfSpaceExt_mul_expC (fun _ => (1 : ℂ)) s₀ (x + r • EuclideanSpace.single j 1, t - s₀)
    simp only [one_mul] at h1
    rw [show (expC s₀ : 𝔼 → ℂ) = fun ξ => expC s₀ ξ from rfl, h1,
      show t - s₀ + s₀ = t by ring]
    exact fourierInv_exp_neg_norm ht _
  rw [hP] at hD
  have hR := (hasDerivAt_halfSpacePoisson_coord j ht x).ofReal_comp
  rw [← hD.unique hR]
  refine Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) x
  simp only [smul_eq_mul, EuclideanSpace.inner_single_right, sub_zero, Complex.ofReal_zero,
    mul_zero]
  rw [show expC t ξ = expC (t - s₀) ξ * expC s₀ ξ by rw [expC_mul_expC]; congr 1; ring]
  simp only [conj_trivial, Complex.ofReal_mul]
  push_cast
  ring

/-- `q(t) = 𝓕⁻(−iξⱼ/|ξ| e^{−2π|ξ|t})(x)` tends to `0` as `t → ∞`. -/
theorem tendsto_fourierInv_rieszCoordSymbol_mul_expC (j : Fin n) (x : 𝔼) :
    Tendsto (fun t => 𝓕⁻ (fun ξ => rieszCoordSymbol j ξ * expC t ξ) x) atTop (𝓝 0) := by
  have h0 : (0 : ℂ) = ∫ _ : 𝔼, (0 : ℂ) := by simp
  rw [h0]
  simp only [Real.fourierInv_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => rexp (-(2 * π * ‖ξ‖ * 1)))
    (Eventually.of_forall fun t => ?_) ?_ (integrable_exp_neg_norm one_pos) ?_
  · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).aestronglyMeasurable).smul
      ((measurable_rieszCoordSymbol j).aestronglyMeasurable.mul
        (by fun_prop : Continuous (expC (n := n) t)).aestronglyMeasurable)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine ae_of_all _ fun ξ => ?_
    rw [Circle.norm_smul, norm_mul, expC, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le (norm_rieszCoordSymbol_le j ξ)).trans ?_
    gcongr
  · refine ae_of_all _ fun ξ => ?_
    rcases eq_or_ne ξ 0 with rfl | h0
    · simp [rieszCoordSymbol_apply]
    have hpos : 0 < 2 * π * ‖ξ‖ := by have := Real.pi_pos; positivity
    have he : Tendsto (fun t : ℝ => rexp (-(2 * π * ‖ξ‖ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
    have := ((Complex.continuous_ofReal.tendsto 0).comp he).const_mul (rieszCoordSymbol j ξ)
    have h2 := this.const_smul (𝐞 (inner ℝ ξ x))
    simpa using h2

theorem tendsto_halfSpaceConjPoisson_atTop (j : Fin n) (x : 𝔼) :
    Tendsto (fun t => halfSpaceConjPoisson n j t x) atTop (𝓝 0) := by
  simp_rw [halfSpaceConjPoisson_eq_rpow]
  have h1 : Tendsto (fun t : ℝ => t ^ 2 + ‖x‖ ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 := (tendsto_rpow_neg_atTop (y := ((n : ℝ) + 1) / 2) (by positivity)).comp h1
  simpa using h2.const_mul (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) * x j)

/-- **The Fourier transform of the conjugate Poisson kernel**:
`𝓕⁻(−iξⱼ/|ξ| e^{−2π|ξ|z})(x) = Q⁽ʲ⁾_z(x)` for `z > 0`. -/
theorem fourierInv_rieszCoordSymbol_mul_expC (j : Fin n) {z : ℝ} (hz : 0 < z) (x : 𝔼) :
    𝓕⁻ (fun ξ => rieszCoordSymbol j ξ * expC z ξ) x = (halfSpaceConjPoisson n j z x : ℂ) := by
  set q : ℝ → ℂ := fun t => 𝓕⁻ (fun ξ => rieszCoordSymbol j ξ * expC t ξ) x
  set Q : ℝ → ℂ := fun t => (halfSpaceConjPoisson n j t x : ℂ)
  have hqd : ∀ t, 0 < t → HasDerivAt q
      (𝓕⁻ (fun ξ => (2 * π * Complex.I * (ξ j : ℂ)) * expC t ξ) x) t := fun t ht => by
    refine (hasDerivAt_fourierInv_mul_expC (measurable_rieszCoordSymbol j).aestronglyMeasurable
      (norm_rieszCoordSymbol_le j) ht x).congr_deriv
        (Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) x)
    have h := rieszCoordSymbol_mul_norm j ξ
    rw [show ((2 * π * ‖ξ‖ : ℝ) : ℂ) = 2 * (π : ℂ) * (‖ξ‖ : ℂ) by push_cast; ring]
    linear_combination (-(2 * (π : ℂ)) * expC t ξ) * h
  have hQd : ∀ t, 0 < t → HasDerivAt Q
      (𝓕⁻ (fun ξ => (2 * π * Complex.I * (ξ j : ℂ)) * expC t ξ) x) t := fun t ht => by
    rw [fourierInv_coord_mul_expC j ht]
    refine (hasDerivAt_halfSpaceConjPoisson j ht x).ofReal_comp.congr_deriv ?_
    congr 1
    ring
  have hS : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
  obtain ⟨a, ha⟩ := hS.exists_eq_add_of_deriv_eq isPreconnected_Ioi
    (fun t ht => (hqd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hQd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hqd t ht).deriv, (hQd t ht).deriv])
  have hlim : Tendsto (fun t => q t - Q t) atTop (𝓝 0) := by
    have h := (tendsto_fourierInv_rieszCoordSymbol_mul_expC j x).sub
      ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_halfSpaceConjPoisson_atTop j x))
    rw [Complex.ofReal_zero, sub_zero] at h
    exact h
  have hconst : Tendsto (fun t => q t - Q t) atTop (𝓝 a) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ha ht]
    ring
  have ha0 : a = 0 := tendsto_nhds_unique hconst hlim
  have := ha hz
  simp only [q, Q, ha0, add_zero] at this
  exact this

/-- **The conjugate Poisson kernel is square integrable** for `z > 0`, as the inverse Fourier
transform of `−iξⱼ/|ξ| e^{−2π|ξ|z} ∈ L¹ ∩ L²`. -/
theorem memLp_halfSpaceConjPoisson (j : Fin n) {z : ℝ} (hz : 0 < z) :
    MemLp (halfSpaceConjPoisson n j z) 2 := by
  have h : MemLp (𝓕⁻ (fun ξ => rieszCoordSymbol j ξ * expC z ξ)) 2 :=
    (Lp.memLp _).ae_eq (coeFn_fourierInv_toLp_ae_eq (integrable_rieszCoordSymbol_mul_expC j hz)
      (memLp_rieszCoordSymbol_mul_expC j hz))
  rw [funext (fourierInv_rieszCoordSymbol_mul_expC j hz)] at h
  exact (Complex.reCLM.comp_memLp' h).ae_eq (ae_of_all _ fun x => by simp)

/-- **A kernel representation of the extension**: if `𝓕⁻(s e^{−2π|ξ|z}) = K` pointwise, with
`|s| ≤ 1` and `K ∈ L²` real, then for `G ∈ L²`, `𝓕⁻(e^{−2π|ξ|z} s G)(x) = ∫ K(x − y) (𝓕⁻ G)(y) dy`,
paired with each `e ∈ F`, by Plancherel's theorem against `e^{−2πi⟨ξ, x⟩} s̄ e^{−2π|ξ|z} e`. -/
theorem halfSpaceExt_smul_eq_integral {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {s : 𝔼 → ℂ} (hs : Measurable s)
    (hs1 : ∀ ξ, ‖s ξ‖ ≤ 1) {z : ℝ} (hz : 0 < z) {K : 𝔼 → ℝ} (hK2 : MemLp K 2)
    (hK : ∀ u, 𝓕⁻ (fun ξ => s ξ * expC z ξ) u = (K u : ℂ)) {G : 𝔼 → F} (hG : MemLp G 2)
    (x : 𝔼) :
    halfSpaceExt (fun ξ => s ξ • G ξ) (x, z) =
      ∫ y, K (x - y) • ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : 𝔼 → F) y := by
  set Ĝ := ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : 𝔼 → F)
  set ψ : 𝔼 → ℂ := fun ξ => (𝐞 (inner ℝ ξ x) : ℂ) * (s ξ * expC z ξ)
  have hψ : ∀ ξ, ‖ψ ξ‖ ≤ rexp (-(2 * π * ‖ξ‖ * z)) := fun ξ => by
    simp only [ψ, norm_mul, Circle.norm_coe, one_mul, expC, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hs1 ξ)
  have hc : Continuous fun ξ : 𝔼 => (𝐞 (inner ℝ ξ x) : ℂ) := by
    simp only [Real.fourierChar_apply]; fun_prop
  have hψm : AEStronglyMeasurable ψ volume :=
    hc.aestronglyMeasurable.mul
      (hs.aestronglyMeasurable.mul (by fun_prop : Continuous (expC (n := n) z)).aestronglyMeasurable)
  have hL : halfSpaceExt (fun ξ => s ξ • G ξ) (x, z) = ∫ ξ, ψ ξ • G ξ := by
    simp only [halfSpaceExt, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [ψ]
    rw [Circle.smul_def, ← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    simp only [expC]
    ring
  have hint : Integrable (fun ξ => ψ ξ • G ξ) :=
    (integrable_exp_smul hG hz).norm.mono' (hψm.smul hG.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hψ ξ) (norm_nonneg _))
  have hint3 : Integrable (fun y => K (x - y) • Ĝ y) :=
    memLp_one_iff_integrable.1 ((hK2.comp_measurePreserving
      (volume.measurePreserving_sub_left x)).smul (Lp.memLp _))
  refine ext_inner_left ℂ fun e => ?_
  have hφm : AEStronglyMeasurable (fun ξ => starRingEnd ℂ (ψ ξ) • e) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hψm).smul aestronglyMeasurable_const
  have hφn : ∀ ξ, ‖starRingEnd ℂ (ψ ξ) • e‖ ≤ rexp (-(2 * π * ‖ξ‖ * z)) * ‖e‖ := fun ξ => by
    rw [norm_smul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hψ ξ) (norm_nonneg _)
  have hφ1 : Integrable (fun ξ => starRingEnd ℂ (ψ ξ) • e) :=
    ((integrable_exp_neg_norm hz).mul_const ‖e‖).mono' hφm (ae_of_all _ hφn)
  have hφ2 : MemLp (fun ξ => starRingEnd ℂ (ψ ξ) • e) 2 :=
    ((memLp_exp_neg_norm hz).mul_const ‖e‖).of_le hφm
      (ae_of_all _ fun ξ => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hφn ξ)
  have hφF : ∀ y, 𝓕⁻ (fun ξ => starRingEnd ℂ (ψ ξ) • e) y = (K (x - y) : ℂ) • e := by
    intro y
    rw [Real.fourierInv_eq]
    have h : ∀ ξ : 𝔼, 𝐞 (inner ℝ ξ y) • (starRingEnd ℂ (ψ ξ) • e) =
        starRingEnd ℂ ((𝐞 (inner ℝ ξ (x - y)) : ℂ) * (s ξ * expC z ξ)) • e := by
      intro ξ
      simp only [ψ, map_mul, Circle.smul_def, smul_smul]
      congr 1
      rw [inner_sub_right, ← fourierChar_mul_conj]
      ring
    simp_rw [h]
    have hF : (∫ ξ, (𝐞 (inner ℝ ξ (x - y)) : ℂ) * (s ξ * expC z ξ)) =
        𝓕⁻ (fun ξ => s ξ * expC z ξ) (x - y) := by
      rw [Real.fourierInv_eq]
      simp only [Circle.smul_def, smul_eq_mul]
    rw [integral_smul_const, integral_conj, hF, hK, Complex.conj_ofReal]
  calc inner ℂ e (halfSpaceExt (fun ξ => s ξ • G ξ) (x, z))
      = ∫ ξ, inner ℂ (starRingEnd ℂ (ψ ξ) • e) (G ξ) := by
        rw [hL, ← integral_inner hint]
        refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
        simp only
        rw [inner_smul_right, inner_smul_left, Complex.conj_conj]
    _ = inner ℂ (hφ2.toLp _) (hG.toLp G) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hφ2.coeFn_toLp, hG.coeFn_toLp] with ξ h1 h2
        rw [h1, h2]
    _ = inner ℂ (𝓕⁻ (hφ2.toLp _) : Lp F 2 volume) (𝓕⁻ (hG.toLp G)) :=
        ((Lp.fourierTransformₗᵢ _ F).symm.inner_map_map (hφ2.toLp _) (hG.toLp G)).symm
    _ = ∫ y, inner ℂ ((K (x - y) : ℂ) • e) (Ĝ y) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_fourierInv_toLp_ae_eq hφ1 hφ2] with y hy
        rw [hy, hφF]
    _ = ∫ y, inner ℂ e (K (x - y) • Ĝ y) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [inner_smul_left, Complex.conj_ofReal, ← Complex.coe_smul, inner_smul_right]
    _ = inner ℂ e (∫ y, K (x - y) • Ĝ y) := integral_inner hint3 e

/-- **The conjugate Poisson integral is the Poisson integral of the Riesz transform**: for
`G ∈ L²` and `z > 0`, `𝓕⁻(e^{−2π|ξ|z} (−iξⱼ/|ξ|) G)(x) = ∫ Q⁽ʲ⁾_z(x − y) (𝓕⁻ G)(y) dy`. -/
theorem halfSpaceExt_rieszCoordSymbol_smul_eq_integral {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (j : Fin n) {z : ℝ} (hz : 0 < z) {G : 𝔼 → F}
    (hG : MemLp G 2) (x : 𝔼) :
    halfSpaceExt (fun ξ => rieszCoordSymbol j ξ • G ξ) (x, z) =
      ∫ y, halfSpaceConjPoisson n j z (x - y) • ((𝓕⁻ (hG.toLp G) : Lp F 2 volume) : 𝔼 → F) y :=
  halfSpaceExt_smul_eq_integral (measurable_rieszCoordSymbol j) (norm_rieszCoordSymbol_le j) hz
    (memLp_halfSpaceConjPoisson j hz) (fourierInv_rieszCoordSymbol_mul_expC j hz) hG x

/-- **The conjugate Poisson integrand is integrable**: `Q⁽ʲ⁾_z(x − ·) f ∈ L¹` for `f ∈ L²`,
`z > 0`. -/
theorem integrable_halfSpaceConjPoisson_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin n) {f : 𝔼 → F} (hf : MemLp f 2) {z : ℝ} (hz : 0 < z) (x : 𝔼) :
    Integrable fun y => halfSpaceConjPoisson n j z (x - y) • f y :=
  memLp_one_iff_integrable.1 (((memLp_halfSpaceConjPoisson j hz).comp_measurePreserving
    (volume.measurePreserving_sub_left x)).smul hf)

end ClassicalAnalysis

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ## Linearity of the extension -/

omit [CompleteSpace F] in
theorem integrable_cexp_halfSpaceExponent_smul {G : EuclideanSpace ℝ (Fin n) → F}
    (hG : HalfSpaceSymbol G) {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : 0 < q.2) :
    Integrable fun ξ => Complex.exp (halfSpaceExponent ξ q) • G ξ :=
  (hG.integrable_exp_smul hq).norm.mono'
    ((continuous_cexp_halfSpaceExponent q).aestronglyMeasurable.smul hG.1)
    (ae_of_all _ fun ξ => by
      rw [norm_smul, norm_cexp_halfSpaceExponent, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le])

omit [CompleteSpace F] in
theorem halfSpaceExt_add {G G' : EuclideanSpace ℝ (Fin n) → F} (hG : HalfSpaceSymbol G)
    (hG' : HalfSpaceSymbol G') {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : 0 < q.2) :
    halfSpaceExt (fun ξ => G ξ + G' ξ) q = halfSpaceExt G q + halfSpaceExt G' q := by
  simp only [halfSpaceExt_eq_integral, smul_add]
  exact integral_add (integrable_cexp_halfSpaceExponent_smul hG hq)
    (integrable_cexp_halfSpaceExponent_smul hG' hq)

omit [CompleteSpace F] in
theorem halfSpaceExt_sum {ι : Type*} (s : Finset ι) {G : ι → EuclideanSpace ℝ (Fin n) → F}
    (hG : ∀ i ∈ s, HalfSpaceSymbol (G i)) {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : 0 < q.2) :
    halfSpaceExt (fun ξ => ∑ i ∈ s, G i ξ) q = ∑ i ∈ s, halfSpaceExt (G i) q := by
  simp only [halfSpaceExt_eq_integral, Finset.smul_sum]
  exact integral_finsetSum _ fun i hi => integrable_cexp_halfSpaceExponent_smul (hG i hi) hq

theorem halfSpaceExt_clm {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    [CompleteSpace F'] (L : F →L[ℂ] F') {G : EuclideanSpace ℝ (Fin n) → F} (hG : HalfSpaceSymbol G)
    {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : 0 < q.2) :
    halfSpaceExt (fun ξ => L (G ξ)) q = L (halfSpaceExt G q) := by
  simp only [halfSpaceExt_eq_integral, ← map_smul]
  exact L.integral_comp_comm (integrable_cexp_halfSpaceExponent_smul hG hq)

omit [CompleteSpace F] in
theorem halfSpaceExt_smul (c : ℂ) (G : EuclideanSpace ℝ (Fin n) → F)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    halfSpaceExt (fun ξ => c • G ξ) q = c • halfSpaceExt G q := by
  simp only [halfSpaceExt_eq_integral, smul_comm _ c]
  exact integral_smul c _

omit [CompleteSpace F] in
/-- `g w` is admissible with `g`, for a constant vector `w`. -/
theorem HalfSpaceSymbol.smul_const {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : HalfSpaceSymbol g) (w : F) : HalfSpaceSymbol fun ξ => g ξ • w :=
  ⟨hg.1.smul aestronglyMeasurable_const, fun z hz => ((hg.2 z hz).mul_const ‖w‖).congr
    (ae_of_all _ fun ξ => by simp only [norm_smul]; ring)⟩

/-- `𝓕⁻(g w) = (𝓕⁻g) w` for a constant vector `w`. -/
theorem halfSpaceExt_smul_const (g : EuclideanSpace ℝ (Fin n) → ℂ) (w : F)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    halfSpaceExt (fun ξ => g ξ • w) q = halfSpaceExt g q • w := by
  simp only [halfSpaceExt_eq_integral, smul_smul, ← smul_eq_mul]
  rw [← integral_smul_const]

end ClassicalAnalysis
