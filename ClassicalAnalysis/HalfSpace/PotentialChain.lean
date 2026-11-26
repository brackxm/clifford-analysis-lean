/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.ConjugatePoisson
public import ClassicalAnalysis.NormalizedRadial.Convolution

/-!
# The chain of potentials of the upper half space, on the Fourier side

On the upper half space `ℝᵐ × (0, ∞)` (points `(x̲, x₀)`), the Poisson kernel `P` is
`𝓕⁻(e^{−2π|ξ|x₀})` and its conjugate `Q` (coordinates `−Q⁽ʲ⁾`) is `𝓕⁻((iξⱼ/|ξ|) e^{−2π|ξ|x₀})`
(`ClassicalAnalysis/HalfSpace/PoissonKernel.lean`, `ConjugatePoisson.lean`). Differentiating in
`x₀` multiplies the symbol by `−2π|ξ|`; integrating in `x₀` divides by it. The chain of harmonic
potentials of [BDeBDeS14] is therefore, for every integer `k`,

`A_k(x̲, x₀) = 𝓕⁻(σ_k e^{−2π|ξ|x₀})(x̲)`,  `B_k⁽ʲ⁾(x̲, x₀) = 𝓕⁻(σ_k (iξⱼ/|ξ|) e^{−2π|ξ|x₀})(x̲)`,

with `σ_k(ξ) = (−2π|ξ|)^{−k−1}` (`chainSymbol`), defined for `k + 1 < m` where `σ_k` is locally
integrable: `k = −1` is the Poisson pair, `k ≤ −2` its `x₀`-derivatives, `k ≥ 0` its iterated
primitives decaying as `x₀ → ∞`. Here, Clifford-free:

* `chainSymbol`, `norm_chainSymbol`, `chainSymbol_mul` — `σ_k`, `|σ_k| = (2π|ξ|)^{−k−1}`,
  `σ_jσ_k = σ_{j+k+1}` off the origin, `σ_k(−2π|ξ|) = σ_{k−1}`;
* `halfSpaceSymbol_of_norm_le` — a symbol with `|G(ξ)| ≤ C|ξ|^s`, `s > −m`, is admissible for the
  extension (`HalfSpaceSymbol`, `ClassicalAnalysis/HalfSpace/FourierExtension.lean`);
* `symbolDist` — the tempered distribution with Fourier transform a given function of power growth
  `|g(ξ)| ≤ C|ξ|^s`, `s > −m` (`isFunctionDist_fourier_symbolDist`);
* `integral_halfSpaceExt_mul` — `∫ 𝓕⁻(e^{−2π|ξ|t}G)(x) φ(x) dx = ∫ e^{−2π|ξ|t}G 𝓕⁻φ`, and
  `tendsto_integral_halfSpaceExt_mul` — **the distributional boundary value**: as `t → 0⁺` these
  tend to `⟨T, φ⟩`, `𝓕T = G`, for every Schwartz `φ`; `isFunctionDist_symbolDist_halfSpaceExt` —
  for `t > 0` the distribution with symbol `e^{−2π|ξ|t}G` is the function `𝓕⁻(e^{−2π|ξ|t}G)`;
* `hasDerivAt_halfSpaceExt_snd`, `hasDerivAt_halfSpaceExt_coord` — the derivatives of the extension
  in `x₀` and in `xⱼ` multiply the symbol by `−2π|ξ|` and `2πiξⱼ`;
* `eq_of_hasDerivAt_of_tendsto` — two functions of `x₀ > 0` with the same derivative, both tending
  to `0` as `x₀ → ∞`, are equal (how the closed forms of the chain are identified).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Module Set
open scoped SchwartzMap FourierTransform InnerProductSpace ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The symbols `σ_k` -/

/-- **The symbol of the `k`-th potential**, `σ_k(ξ) = (−2π|ξ|)^{−k−1}`: `σ_{−1} = 1` (the Poisson
pair), `σ_{k−1} = −2π|ξ| σ_k` (the derivative in `x₀`). -/
def chainSymbol (k : ℤ) (ξ : 𝔼) : ℂ := (((-(2 * π * ‖ξ‖)) ^ (-k - 1) : ℝ) : ℂ)

theorem chainSymbol_neg_one (ξ : 𝔼) : chainSymbol (-1) ξ = 1 := by
  simp [chainSymbol]

theorem norm_chainSymbol (k : ℤ) (ξ : 𝔼) :
    ‖chainSymbol k ξ‖ = (2 * π) ^ ((-k - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ) := by
  rw [chainSymbol, Complex.norm_real, norm_zpow, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity), Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

theorem measurable_chainSymbol (k : ℤ) : Measurable (chainSymbol (m := m) k) :=
  Complex.measurable_ofReal.comp (by fun_prop)

theorem chainSymbol_mul {j k : ℤ} {ξ : 𝔼} (hξ : ξ ≠ 0) :
    chainSymbol j ξ * chainSymbol k ξ = chainSymbol (j + k + 1) ξ := by
  have h : -(2 * π * ‖ξ‖) ≠ 0 := by
    have := norm_pos_iff.2 hξ; have := Real.pi_pos; intro h; nlinarith
  rw [chainSymbol, chainSymbol, chainSymbol, ← Complex.ofReal_mul, ← zpow_add₀ h]
  ring_nf

/-- `−2π|ξ| σ_k = σ_{k−1}`. -/
theorem neg_two_pi_norm_mul_chainSymbol (k : ℤ) {ξ : 𝔼} (hξ : ξ ≠ 0) :
    ((-(2 * π * ‖ξ‖) : ℝ) : ℂ) * chainSymbol k ξ = chainSymbol (k - 1) ξ := by
  have h : -(2 * π * ‖ξ‖) ≠ 0 := by
    have := norm_pos_iff.2 hξ; have := Real.pi_pos; intro h; nlinarith
  rw [chainSymbol, chainSymbol, ← Complex.ofReal_mul, ← zpow_one_add₀ h]
  ring_nf

/-! ## Admissible symbols of power growth -/

/-- `(1 + r)ᴺ e^{−cr} ≤ e^c N!/cᴺ` for `r ≥ 0`, `c > 0`. -/
theorem one_add_pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) ^ N * Real.exp (-(c * r)) ≤ Real.exp c * N.factorial / c ^ N := by
  have hkey := Real.pow_div_factorial_le_exp (x := c * (1 + r)) (by positivity) N
  rw [div_le_iff₀ (by positivity)] at hkey
  have he : Real.exp (-(c * r)) * Real.exp (c * (1 + r)) = Real.exp c := by
    rw [← Real.exp_add]; congr 1; ring
  rw [le_div_iff₀ (by positivity)]
  calc (1 + r) ^ N * Real.exp (-(c * r)) * c ^ N
      = (c * (1 + r)) ^ N * Real.exp (-(c * r)) := by rw [mul_pow]; ring
    _ ≤ (Real.exp (c * (1 + r)) * N.factorial) * Real.exp (-(c * r)) := by gcongr
    _ = Real.exp c * N.factorial := by rw [← he]; ring

/-- `|ξ|^s (1 + |ξ|) e^{−2π|ξ|z}` is integrable for `s > −m`, `z > 0`. -/
theorem integrable_rpow_mul_one_add_mul_exp {s : ℝ} (hs : -(m : ℝ) < s) {z : ℝ} (hz : 0 < z) :
    Integrable fun ξ : 𝔼 => ‖ξ‖ ^ s * ((1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) + max s 0 + 1)
  have hfin : (finrank ℝ 𝔼 : ℝ) = m := by simp
  have hi := integrable_norm_rpow_mul_one_add_rpow_neg (V := 𝔼) (σ := s) (k := (N : ℝ) - 1)
    (by rw [hfin]; exact hs) (by rw [hfin]; linarith)
  set c := 2 * π * z with hc
  have hc0 : 0 < c := by positivity
  refine (hi.const_mul (Real.exp c * N.factorial / c ^ N)).mono'
    ((measurable_norm.pow_const s).mul (by fun_prop : Measurable fun ξ : 𝔼 =>
      (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z)))).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  have hr := norm_nonneg ξ
  have h1 : 0 < 1 + ‖ξ‖ := by positivity
  have hb := one_add_pow_mul_exp_neg_le hc0 N hr
  have hsplit : (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z)) =
      ((1 + ‖ξ‖) ^ N * Real.exp (-(c * ‖ξ‖))) * (1 + ‖ξ‖) ^ (-((N : ℝ) - 1)) := by
    rw [show -((N : ℝ) - 1) = 1 - (N : ℝ) by ring, Real.rpow_sub h1, Real.rpow_one,
      Real.rpow_natCast, hc]
    field_simp
  rw [Real.norm_of_nonneg (by positivity), hsplit]
  calc ‖ξ‖ ^ s * (((1 + ‖ξ‖) ^ N * Real.exp (-(c * ‖ξ‖))) * (1 + ‖ξ‖) ^ (-((N : ℝ) - 1)))
      ≤ ‖ξ‖ ^ s * ((Real.exp c * N.factorial / c ^ N) * (1 + ‖ξ‖) ^ (-((N : ℝ) - 1))) := by
        gcongr
    _ = _ := by ring

/-- **A symbol of power growth**: `g` is a.e. strongly measurable with `|g(ξ)| ≤ C|ξ|^s` for some
`s > −m`, so that `φ ↦ ∫ g φ` is a tempered distribution. -/
def IsPowerSymbol (g : 𝔼 → ℂ) : Prop :=
  AEStronglyMeasurable g ∧ ∃ s C : ℝ, -(m : ℝ) < s ∧ ∀ ξ, ‖g ξ‖ ≤ C * ‖ξ‖ ^ s

theorem IsPowerSymbol.integrable_mul {g : 𝔼 → ℂ} (hg : IsPowerSymbol g) (φ : 𝓢(𝔼, ℂ)) :
    Integrable fun ξ => g ξ * φ ξ := by
  obtain ⟨hm, s, C, hs, hb⟩ := hg
  exact integrable_weight_mul_schwartz hm (by simpa using hs) hb φ

/-- **A symbol of power growth is admissible**, with values in any normed group:
`|G(ξ)| ≤ C|ξ|^s`, `s > −m`. -/
theorem halfSpaceSymbol_of_norm_le {F : Type*} [NormedAddCommGroup F]
    {g : 𝔼 → F} (hm : AEStronglyMeasurable g) {s C : ℝ} (hs : -(m : ℝ) < s)
    (hb : ∀ ξ, ‖g ξ‖ ≤ C * ‖ξ‖ ^ s) : HalfSpaceSymbol g := by
  refine ⟨hm, fun z hz => ((integrable_rpow_mul_one_add_mul_exp hs hz).const_mul C).mono'
    (((by fun_prop : Continuous fun ξ : 𝔼 =>
      (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z))).aestronglyMeasurable).mul hm.norm)
    (ae_of_all _ fun ξ => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  calc (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z)) * ‖g ξ‖
      ≤ (1 + ‖ξ‖) * Real.exp (-(2 * π * ‖ξ‖ * z)) * (C * ‖ξ‖ ^ s) := by gcongr; exact hb ξ
    _ = _ := by ring

/-- **An admissible symbol**: a symbol of power growth can be extended to the half space. -/
theorem IsPowerSymbol.halfSpaceSymbol {g : 𝔼 → ℂ} (hg : IsPowerSymbol g) : HalfSpaceSymbol g := by
  obtain ⟨hm, s, C, hs, hb⟩ := hg
  exact halfSpaceSymbol_of_norm_le hm hs hb

/-- `σ_k b` is of power growth for `k + 1 < m` and `b` bounded. -/
theorem isPowerSymbol_chainSymbol_mul {k : ℤ} (hk : k + 1 < m) {b : 𝔼 → ℂ}
    (hb : AEStronglyMeasurable b) {B : ℝ} (hB : ∀ ξ, ‖b ξ‖ ≤ B) :
    IsPowerSymbol fun ξ => chainSymbol k ξ * b ξ := by
  have hk' : (k : ℝ) + 1 < m := by exact_mod_cast hk
  refine ⟨(measurable_chainSymbol k).aestronglyMeasurable.mul hb, ((-k - 1 : ℤ) : ℝ),
    (2 * π) ^ ((-k - 1 : ℤ) : ℝ) * B, by push_cast; linarith, fun ξ => ?_⟩
  rw [norm_mul, norm_chainSymbol]
  calc (2 * π) ^ ((-k - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ) * ‖b ξ‖
      ≤ (2 * π) ^ ((-k - 1 : ℤ) : ℝ) * ‖ξ‖ ^ ((-k - 1 : ℤ) : ℝ) * B := by gcongr; exact hB ξ
    _ = _ := by ring

/-! ## The distribution with a given symbol -/

open Classical in
/-- **The tempered distribution whose Fourier transform is the function `g`**, for `g` of power
growth (`IsPowerSymbol`; `0` otherwise): `⟨T, φ⟩ = ∫ g 𝓕⁻φ`. -/
def symbolDist (g : 𝔼 → ℂ) : 𝓢'(𝔼, ℂ) :=
  if h : IsPowerSymbol g then
    𝓕⁻ (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(𝔼, ℂ) ℂ
      (weightCLM h.1 (σ := h.2.choose) (C := h.2.choose_spec.choose)
        (by simpa using h.2.choose_spec.choose_spec.1) h.2.choose_spec.choose_spec.2))
  else 0

/-- **`𝓕[symbolDist g] = g`.** -/
theorem isFunctionDist_fourier_symbolDist {g : 𝔼 → ℂ} (hg : IsPowerSymbol g) :
    IsFunctionDist (𝓕 (symbolDist g)) g := fun φ => by
  refine ⟨hg.integrable_mul φ, ?_⟩
  simp only [symbolDist, hg, ↓reduceDIte, FourierTransform.fourier_fourierInv_eq]
  rfl

theorem symbolDist_apply {g : 𝔼 → ℂ} (hg : IsPowerSymbol g) (φ : 𝓢(𝔼, ℂ)) :
    symbolDist g φ = ∫ ξ, g ξ * (𝓕⁻ φ) ξ :=
  apply_eq_integral_fourierInv (isFunctionDist_fourier_symbolDist hg) φ

/-- A distribution whose Fourier transform is the function `g` is `symbolDist g`. -/
theorem eq_symbolDist {T : 𝓢'(𝔼, ℂ)} {g : 𝔼 → ℂ} (hg : IsPowerSymbol g)
    (hT : IsFunctionDist (𝓕 T) g) : T = symbolDist g := by
  ext φ
  rw [apply_eq_integral_fourierInv hT, symbolDist_apply hg]

theorem IsPowerSymbol.expC_mul {G : 𝔼 → ℂ} (hG : IsPowerSymbol G) (t : ℝ) (ht : 0 ≤ t) :
    IsPowerSymbol fun ξ => expC t ξ * G ξ := by
  obtain ⟨hm, s, C, hs, hb⟩ := hG
  refine ⟨(by fun_prop : Continuous (expC (n := m) t)).aestronglyMeasurable.mul hm, s, C, hs,
    fun ξ => ?_⟩
  rw [norm_mul, expC, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans (hb ξ)
  have := norm_nonneg ξ; have := Real.pi_pos; rw [neg_nonpos]; positivity

/-! ## The scalar members of the chain -/

/-- **The scalar distribution with symbol `σ_k e^{−2π|ξ|t}`**: for `t > 0` the potential
`A_k(·, t)`, for `t = 0` its boundary value `a_k`. -/
def chainDistA (k : ℤ) (t : ℝ) : 𝓢'(𝔼, ℂ) := symbolDist fun ξ => expC t ξ * chainSymbol k ξ

/-- **The coordinate distribution with symbol `σ_k (iξⱼ/|ξ|) e^{−2π|ξ|t}`**: for `t > 0` the `j`-th
coordinate of `B_k(·, t)`, for `t = 0` that of its boundary value `b_k`. -/
def chainDistB (k : ℤ) (t : ℝ) (j : Fin m) : 𝓢'(𝔼, ℂ) :=
  symbolDist fun ξ => expC t ξ * (chainSymbol k ξ * -rieszCoordSymbol j ξ)

theorem isPowerSymbol_chainA {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t) :
    IsPowerSymbol fun ξ : 𝔼 => expC t ξ * chainSymbol k ξ := by
  have h := isPowerSymbol_chainSymbol_mul hk (b := fun _ : 𝔼 => (1 : ℂ))
    aestronglyMeasurable_const (B := 1) (fun _ => by simp)
  simpa using h.expC_mul t ht

theorem isPowerSymbol_chainB {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t) (j : Fin m) :
    IsPowerSymbol fun ξ : 𝔼 => expC t ξ * (chainSymbol k ξ * -rieszCoordSymbol j ξ) :=
  (isPowerSymbol_chainSymbol_mul hk (b := fun ξ => -rieszCoordSymbol j ξ)
    (measurable_rieszCoordSymbol j).neg.aestronglyMeasurable
    (B := 1) fun ξ => by rw [norm_neg]; exact norm_rieszCoordSymbol_le j ξ).expC_mul t ht

theorem isFunctionDist_fourier_chainDistA {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t) :
    IsFunctionDist (𝓕 (chainDistA k t)) fun ξ : 𝔼 => expC t ξ * chainSymbol k ξ :=
  isFunctionDist_fourier_symbolDist (isPowerSymbol_chainA hk ht)

theorem isFunctionDist_fourier_chainDistB {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin m) :
    IsFunctionDist (𝓕 (chainDistB k t j))
      fun ξ : 𝔼 => expC t ξ * (chainSymbol k ξ * -rieszCoordSymbol j ξ) :=
  isFunctionDist_fourier_symbolDist (isPowerSymbol_chainB hk ht j)

/-! ## The extension against test functions -/

/-- **`∫ 𝓕⁻(e^{−2π|ξ|t}G) φ = ∫ e^{−2π|ξ|t} G 𝓕⁻φ`** for an admissible `G`, `t > 0`. -/
theorem integral_halfSpaceExt_mul {G : 𝔼 → ℂ} (hG : HalfSpaceSymbol G) {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(𝔼, ℂ)) :
    ∫ x, halfSpaceExt G (x, t) * φ x =
      ∫ ξ, (Real.exp (-(2 * π * ‖ξ‖ * t)) : ℂ) * G ξ * (𝓕⁻ φ) ξ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := -innerₗ 𝔼) Real.continuous_fourierChar
    (continuous_inner.neg.congr fun p => by simp)
    (hG.integrable_exp_smul ht) (φ.integrable (μ := volume))
  have hL : (-innerₗ 𝔼).flip = -innerₗ 𝔼 := by ext v w; simp [real_inner_comm]
  rw [hL] at h
  simp only [smul_eq_mul] at h
  have e1 : ∀ g : 𝔼 → ℂ, VectorFourier.fourierIntegral 𝐞 volume (-innerₗ 𝔼) g = 𝓕⁻ g :=
    fun g => rfl
  rw [e1, e1] at h
  simp only [halfSpaceExt]
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [SchwartzMap.fourierInv_coe, Complex.real_smul]

/-- **The distributional boundary value of the extension**: for `G` of power growth and every
Schwartz `φ`, `∫ 𝓕⁻(e^{−2π|ξ|t}G)(x) φ(x) dx → ⟨T, φ⟩` as `t → 0⁺`, `𝓕T = G`. -/
theorem tendsto_integral_halfSpaceExt_mul {G : 𝔼 → ℂ} (hG : IsPowerSymbol G) (φ : 𝓢(𝔼, ℂ)) :
    Tendsto (fun t => ∫ x, halfSpaceExt G (x, t) * φ x) (𝓝[>] 0) (𝓝 (symbolDist G φ)) := by
  rw [symbolDist_apply hG]
  have hint := hG.integrable_mul (𝓕⁻ φ)
  refine (tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖G ξ * (𝓕⁻ φ) ξ‖)
    (F := fun t ξ => ((Real.exp (-(2 * π * ‖ξ‖ * t)) : ℝ) : ℂ) * G ξ * (𝓕⁻ φ) ξ)
    (Eventually.of_forall fun t => ?_) ?_ hint.norm (ae_of_all _ fun ξ => ?_)).congr' ?_
  · exact ((by fun_prop : Continuous fun ξ : 𝔼 =>
      ((Real.exp (-(2 * π * ‖ξ‖ * t)) : ℝ) : ℂ)).aestronglyMeasurable.mul hG.1).mul
      (𝓕⁻ φ).continuous.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun ξ => ?_
    have ht : (0 : ℝ) < t := ht
    rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
      have := norm_nonneg ξ; have := Real.pi_pos; rw [neg_nonpos]; positivity))
  · have h := ((by fun_prop : Continuous fun t : ℝ =>
      ((Real.exp (-(2 * π * ‖ξ‖ * t)) : ℝ) : ℂ) * G ξ * (𝓕⁻ φ) ξ).tendsto 0)
    simp only [mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (integral_halfSpaceExt_mul hG.halfSpaceSymbol ht φ).symm

/-- `‖𝓕⁻(e^{−2π|ξ|t}G)(x)‖ ≤ ∫ e^{−2π|ξ|t}‖G‖`. -/
theorem norm_halfSpaceExt_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (G : 𝔼 → F) (q : 𝔼 × ℝ) :
    ‖halfSpaceExt G q‖ ≤ ∫ ξ, ‖Real.exp (-(2 * π * ‖ξ‖ * q.2)) • G ξ‖ := by
  rw [halfSpaceExt, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- **For `t > 0` the distribution with symbol `e^{−2π|ξ|t}G` is the function
`𝓕⁻(e^{−2π|ξ|t}G)`.** -/
theorem isFunctionDist_symbolDist_halfSpaceExt {G : 𝔼 → ℂ} (hG : IsPowerSymbol G) {t : ℝ}
    (ht : 0 < t) :
    IsFunctionDist (symbolDist fun ξ => expC t ξ * G ξ) fun x => halfSpaceExt G (x, t) :=
  fun φ => by
  have hc : Continuous fun x => halfSpaceExt G (x, t) :=
    (contDiffOn_halfSpaceExt hG.halfSpaceSymbol).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun _ => ht
  refine ⟨(φ.integrable (μ := volume)).bdd_mul
    (c := ∫ ξ, ‖Real.exp (-(2 * π * ‖ξ‖ * t)) • G ξ‖) hc.aestronglyMeasurable
    (ae_of_all _ fun x => norm_halfSpaceExt_le G (x, t)), ?_⟩
  rw [symbolDist_apply (hG.expC_mul t ht.le), integral_halfSpaceExt_mul hG.halfSpaceSymbol ht]

/-! ## Derivatives of the extension -/

section Deriv

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **The derivative in `x₀`** multiplies the symbol by `−2π|ξ|`. -/
theorem hasDerivAt_halfSpaceExt_snd {G : 𝔼 → F} (hG : HalfSpaceSymbol G) {t : ℝ} (ht : 0 < t)
    (x : 𝔼) :
    HasDerivAt (fun s => halfSpaceExt G (x, s))
      (halfSpaceExt (fun ξ => (-(2 * π * ‖ξ‖ : ℝ) : ℂ) • G ξ) (x, t)) t := by
  have hin : HasDerivAt (fun s : ℝ => (x, s)) ((0 : 𝔼), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hD := (hasFDerivAt_halfSpaceExt hG (q := (x, t)) ht).comp_hasDerivAt t hin
  rw [← (hasFDerivAt_halfSpaceExt hG (q := (x, t)) ht).fderiv, fderiv_halfSpaceExt hG ht] at hD
  refine hD.congr_deriv (Real.fourierInv_congr_ae (ae_of_all _ fun ξ => ?_) x)
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, zero_sub, mul_one, ← smul_assoc,
    Complex.real_smul]
  congr 1
  push_cast
  ring

/-- **The derivative in `xⱼ`** multiplies the symbol by `2πiξⱼ`. -/
theorem hasDerivAt_halfSpaceExt_coord {G : 𝔼 → F} (hG : HalfSpaceSymbol G) {t : ℝ} (ht : 0 < t)
    (x : 𝔼) (j : Fin m) :
    HasDerivAt (fun r : ℝ => halfSpaceExt G (x + r • EuclideanSpace.single j 1, t))
      (halfSpaceExt (fun ξ => (2 * π * Complex.I * (ξ j : ℂ)) • G ξ) (x, t)) 0 := by
  have hv : HasDerivAt (fun r : ℝ => x + r • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hin : HasDerivAt (fun r : ℝ => (x + r • EuclideanSpace.single j (1 : ℝ), t))
      (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)) 0 := hv.prodMk (hasDerivAt_const _ _)
  have hq0 : (x, t) = (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ), t) := by simp
  have hD := (hasFDerivAt_halfSpaceExt hG (q := (x, t)) ht).comp_hasDerivAt_of_eq 0 hin hq0
  rw [← (hasFDerivAt_halfSpaceExt hG (q := (x, t)) ht).fderiv, fderiv_halfSpaceExt hG ht] at hD
  refine hD.congr_deriv (Real.fourierInv_congr_ae (ae_of_all _ fun ξ => ?_) x)
  simp only [EuclideanSpace.inner_single_right, Complex.ofReal_zero, mul_zero, sub_zero,
    conj_trivial, one_mul, ← smul_assoc, Complex.real_smul]
  congr 1
  push_cast
  ring

/-- **Uniqueness of potentials decaying in `x₀`**: two functions with the same derivative on
`x₀ > 0`, both tending to `0` as `x₀ → ∞`, agree on `x₀ > 0`. -/
theorem eq_of_hasDerivAt_of_tendsto {f g : ℝ → F} {f' : ℝ → F}
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hg : ∀ t, 0 < t → HasDerivAt g (f' t) t)
    (hf0 : Tendsto f atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    f t = g t :=
  eq_of_hasDerivAt_of_tendsto_filter (eventually_gt_atTop 0) hf hg hf0 hg0 ht

/-- `𝓕⁻(e^{−2π|ξ|t}G)(x) → 0` as `t → ∞`. -/
theorem tendsto_halfSpaceExt_atTop (hm : 0 < m) {G : 𝔼 → F} (hG : HalfSpaceSymbol G) (x : 𝔼) :
    Tendsto (fun t => halfSpaceExt G (x, t)) atTop (𝓝 0) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have h0 : (0 : F) = ∫ _ : 𝔼, (0 : F) := by simp
  rw [h0]
  simp only [halfSpaceExt, Real.fourierInv_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ => ‖Real.exp (-(2 * π * ‖ξ‖ * 1)) • G ξ‖) (Eventually.of_forall fun t => ?_) ?_
    (hG.integrable_exp_smul one_pos).norm ?_
  · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
      ).aestronglyMeasurable).smul ((by fun_prop : Continuous fun ξ : 𝔼 =>
        Real.exp (-(2 * π * ‖ξ‖ * t))).aestronglyMeasurable.smul hG.1)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    refine ae_of_all _ fun ξ => ?_
    rw [Circle.norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
  · filter_upwards [Measure.ae_ne volume 0] with ξ h0
    have hpos : 0 < 2 * π * ‖ξ‖ := by have := Real.pi_pos; positivity
    have he : Tendsto (fun t : ℝ => Real.exp (-(2 * π * ‖ξ‖ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
    have h2 := (he.smul_const (G ξ)).const_smul (𝐞 (inner ℝ ξ x))
    simpa using h2

end Deriv

/-! ## The boundary values in the families `T*`, `U*` -/

/-- `(‖ξ‖ : ℂ)^(n : ℂ) = ‖ξ‖ⁿ` for an integer `n`. -/
theorem norm_cpow_intCast (ξ : 𝔼) (n : ℤ) :
    (‖ξ‖ : ℂ) ^ ((n : ℂ)) = ((‖ξ‖ ^ n : ℝ) : ℂ) := by
  rw [Complex.cpow_intCast, Complex.ofReal_zpow]

/-- **`a_k = (−2π)^{−k−1}/N(−k−1) T*_{−m+k+1}`**, `N(s) = π^{(s+m)/2}/Γ((s+m)/2)`: the boundary
value of `A_k` in the family `T*`, `k + 1 < m`. -/
theorem chainDistA_zero_eq_tStar [Nontrivial 𝔼] {k : ℤ} (hk : k + 1 < m) :
    chainDistA (m := m) k 0 = ((((-(2 * π)) ^ (-k - 1) : ℝ) : ℂ) /
      radialNormalizer 𝔼 ((-k - 1 : ℤ) : ℂ)) • tStar 𝔼 (-(m : ℂ) + k + 1) := by
  have hfin : (finrank ℝ 𝔼 : ℂ) = m := by simp
  have hk' : (k : ℝ) + 1 < m := by exact_mod_cast hk
  have hN : radialNormalizer 𝔼 ((-k - 1 : ℤ) : ℂ) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; linarith)
  symm
  refine eq_symbolDist (isPowerSymbol_chainA hk le_rfl) ?_
  rw [FourierTransform.fourier_smul]
  refine ((isFunctionDist_fourier_tStar (by simp; linarith)).smul _).congr_ae
    (ae_of_all _ fun ξ => ?_)
  have he : -(-(m : ℂ) + k + 1) - (finrank ℝ 𝔼 : ℂ) = ((-k - 1 : ℤ) : ℂ) := by
    rw [hfin]; push_cast; ring
  simp only [he, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul, chainSymbol, norm_cpow_intCast]
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hN]
  rw [← Complex.ofReal_mul, ← mul_zpow, neg_mul]

/-- **`b_k = −(−2π)^{−k−1}/N(−k) U*_{−m+k+1}`**, coordinate `j`: the boundary value of `B_k` in the
family `U*`, `k + 1 < m`. -/
theorem chainDistB_zero_eq_uStar [Nontrivial 𝔼] {k : ℤ} (hk : k + 1 < m) (j : Fin m) :
    chainDistB (m := m) k 0 j = (-((((-(2 * π)) ^ (-k - 1) : ℝ) : ℂ) /
      radialNormalizer 𝔼 ((-k : ℤ) : ℂ))) • uStar 𝔼 (EuclideanSpace.single j 1) (-(m : ℂ) + k + 1) := by
  have hfin : (finrank ℝ 𝔼 : ℂ) = m := by simp
  have hk' : (k : ℝ) + 1 < m := by exact_mod_cast hk
  have hN : radialNormalizer 𝔼 ((-k : ℤ) : ℂ) ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; linarith)
  symm
  refine eq_symbolDist (isPowerSymbol_chainB hk le_rfl j) ?_
  rw [FourierTransform.fourier_smul]
  refine ((isFunctionDist_fourier_uStar _ (by simp; linarith)).smul _).congr_ae
    (ae_of_all _ fun ξ => ?_)
  have he : -(-(m : ℂ) + k + 1) - (finrank ℝ 𝔼 : ℂ) = ((-k - 1 : ℤ) : ℂ) := by
    rw [hfin]; push_cast; ring
  have he' : ((-k - 1 : ℤ) : ℂ) + 1 = ((-k : ℤ) : ℂ) := by push_cast; ring
  simp only [he, he', expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
    chainSymbol, norm_cpow_intCast, rieszCoordSymbol_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul]
  rw [show -(2 * π * ‖ξ‖) = -(2 * π) * ‖ξ‖ by ring, mul_zpow]
  field_simp
  push_cast
  ring

/-- **`a_{−1} = δ`**. -/
theorem chainDistA_neg_one_zero_eq_delta (hm : 0 < m) : chainDistA (m := m) (-1) 0 =
    TemperedDistribution.delta (0 : 𝔼) := by
  refine (eq_symbolDist (isPowerSymbol_chainA (by omega) le_rfl) ?_).symm
  rw [TemperedDistribution.fourier_delta_zero]
  intro φ
  simp only [chainSymbol_neg_one, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one,
    mul_one, one_mul]
  exact ⟨φ.integrable, rfl⟩

end ClassicalAnalysis
