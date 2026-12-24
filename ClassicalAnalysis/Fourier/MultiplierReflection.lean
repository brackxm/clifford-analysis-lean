/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.OperatorMultiplierSymmetry
public import ClassicalAnalysis.Fourier.FourierMultiplierL2
public import ClassicalAnalysis.DistributionTheory.TemperedProduct

/-!
# Fourier multipliers, reflection and conjugation on `L²(ℝⁿ)`; the Hilbert formulae of the line

For a complete complex inner product space `F` and `ℝⁿ = EuclideanSpace ℝ (Fin n)`:

* `reflectionL2` — the reflection `f ↦ f(−·)` on `L²(ℝⁿ; F)`; `fourier_reflectionL2` — it commutes
  with the Fourier transform, `fourierInv_eq_reflectionL2_fourier` — `𝓕⁻ = R𝓕`;
  `opFourierMultiplierL2_reflectionL2` — `T_σ R = R T_{σ(−·)}`; `opFourierMultiplierL2_fourier` —
  `T_σ 𝓕 = 𝓕 (σ(−·) ·)`;
* `opFourierMultiplierL2_tendsto_diffQuot` — a Fourier multiplier commutes with the `L²`
  derivative along `w` (the limit of the difference quotients `t⁻¹(f(· + tw) − f)`);
* the Riesz transforms (`rieszTransformL2`) commute with translations and with dilations by
  `a > 0`, anticommute with the reflection, and commute with the complex conjugation `conjL2`
  (`rieszTransformL2_translateL2`, …, `conjL2_rieszTransformL2`);
* on the line ([BDKD10, §1]): the Hilbert operator `H = i𝓢` with `H[g] = g` gives the Hilbert
  formulae `H[u] = iv`, `H[iv] = u` and `g = (1 + H)[u] = (1 + H)[iv]` for `u = Re g`, `v = Im g`
  (`lineHilbertL2_hilbert_formulae`), the formula `H[𝓕f] = −𝓕[sgn t f(t)]`
  (`lineHilbertL2_fourier`) and the causal spectrum `𝓕[g] = (1 + sgn ω)𝓕[u]`
  (`fourier_eq_of_lineHilbertL2_eq_self`);
* `fourierMultiplierL2_temperedConvolve` — [BDKD10, (94)]: a tempered kernel `K` with a bounded
  measurable symbol `𝓕K = σ` acts on `L²` as `T_σ`: `T_σf = K ∗ f` on Schwartz functions,
  `‖T_σg‖ ≤ C‖g‖`, translation invariant, and dilation invariant when `σ` is homogeneous of degree `0`;
* `apply_schwartzDilation_of_isFunctionDist_fourier` — a kernel whose symbol is homogeneous of degree
  `q` is homogeneous of degree `−n − q`: `⟨K, φ(a ·)⟩ = a^q⟨K, φ⟩` (`fourierInv_schwartzDilation_apply`).

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap Filter Module Topology
open scoped ComplexInnerProductSpace RealInnerProductSpace ENNReal

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

local notation "L2" => Lp F 2 (volume : Measure 𝔼)

local notation "L2ℂ" => Lp ℂ 2 (volume : Measure 𝔼)

/-! ## The reflection -/

omit [CompleteSpace F] in
private theorem quasiMeasurePreserving_neg_euclidean :
    QuasiMeasurePreserving (fun x : 𝔼 => -x) volume volume :=
  (Measure.measurePreserving_neg (volume : Measure 𝔼)).quasiMeasurePreserving

/-- **The reflection** `f ↦ f(−·)` on `L²(ℝⁿ; F)`. -/
def reflectionL2 : L2 →L[ℂ] L2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : 𝔼 => -x)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

omit [CompleteSpace F] in
theorem coeFn_reflectionL2 (g : L2) : (reflectionL2 g : 𝔼 → F) =ᵐ[volume] fun x => g (-x) :=
  Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_neg volume)

omit [CompleteSpace F] in
theorem reflectionL2_reflectionL2 (g : L2) : reflectionL2 (reflectionL2 g) = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectionL2 (reflectionL2 g),
    quasiMeasurePreserving_neg_euclidean.tendsto_ae.eventually (coeFn_reflectionL2 g)] with x h1 h2
  rw [h1, h2, neg_neg]

variable (F) in
/-- The reflection `f ↦ f(−·)` of Schwartz functions. -/
private def schwartzNeg : 𝓢(𝔼, F) →L[ℂ] 𝓢(𝔼, F) :=
  compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := 𝔼))

omit [CompleteSpace F] in
private theorem reflectionL2_toLp (f : 𝓢(𝔼, F)) :
    reflectionL2 (f.toLp 2) = (schwartzNeg F f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectionL2 (f.toLp 2), (schwartzNeg F f).coeFn_toLp 2 volume,
    quasiMeasurePreserving_neg_euclidean.tendsto_ae.eventually (f.coeFn_toLp 2 volume)]
    with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- **The Fourier transform commutes with the reflection**: `𝓕[f(−·)] = (𝓕f)(−·)`. -/
theorem fourier_reflectionL2 (g : L2) : 𝓕 (reflectionL2 g) = reflectionL2 (𝓕 g) := by
  refine eq_of_schwartz ((Lp.fourierTransformₗᵢ 𝔼 F).continuous.comp reflectionL2.continuous)
    (reflectionL2.continuous.comp (Lp.fourierTransformₗᵢ 𝔼 F).continuous) (fun f => ?_) g
  change 𝓕 (reflectionL2 (f.toLp 2)) = reflectionL2 (𝓕 (f.toLp 2))
  rw [reflectionL2_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, reflectionL2_toLp]
  congr 1
  ext ξ
  exact Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := 𝔼)) (f : 𝔼 → F) ξ

/-- `𝓕⁻ = R𝓕` on `L²`. -/
theorem fourierInv_eq_reflectionL2_fourier (g : L2) : 𝓕⁻ g = reflectionL2 (𝓕 g) := by
  refine eq_of_schwartz (Lp.fourierTransformₗᵢ 𝔼 F).symm.continuous
    (reflectionL2.continuous.comp (Lp.fourierTransformₗᵢ 𝔼 F).continuous) (fun f => ?_) g
  change 𝓕⁻ (f.toLp 2) = reflectionL2 (𝓕 (f.toLp 2))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq, reflectionL2_toLp]
  rfl

private theorem fourierInv_reflectionL2 (g : L2) : 𝓕⁻ (reflectionL2 g) = reflectionL2 (𝓕⁻ g) := by
  rw [fourierInv_eq_reflectionL2_fourier, fourierInv_eq_reflectionL2_fourier, fourier_reflectionL2]

/-- `𝓕𝓕 = R` on `L²`. -/
theorem fourier_fourier_eq_reflectionL2 (g : L2) : 𝓕 (𝓕 g) = reflectionL2 g := by
  have h : 𝓕⁻ (𝓕 g) = g := (Lp.fourierTransformₗᵢ 𝔼 F).symm_apply_apply g
  rw [fourierInv_eq_reflectionL2_fourier] at h
  calc 𝓕 (𝓕 g) = reflectionL2 (reflectionL2 (𝓕 (𝓕 g))) := (reflectionL2_reflectionL2 _).symm
    _ = reflectionL2 g := by rw [h]

omit [CompleteSpace F] in
private theorem IsL2Symbol.comp_neg {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ) :
    IsL2Symbol (fun ξ => σ (-ξ)) := by
  obtain ⟨C, hC⟩ := hσ.bdd
  exact ⟨hσ.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_neg_euclidean,
    ⟨C, fun ξ => hC _⟩⟩

omit [CompleteSpace F] in
private theorem opSymbolMulL2_reflectionL2 {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ) (g : L2) :
    opSymbolMulL2 σ (reflectionL2 g) = reflectionL2 (opSymbolMulL2 (fun ξ => σ (-ξ)) g) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_opSymbolMulL2 hσ (reflectionL2 g), coeFn_reflectionL2 g,
    coeFn_reflectionL2 (opSymbolMulL2 (fun ξ => σ (-ξ)) g),
    quasiMeasurePreserving_neg_euclidean.tendsto_ae.eventually
      (coeFn_opSymbolMulL2 hσ.comp_neg g)] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, neg_neg]

/-- **A Fourier multiplier and the reflection**: `T_σ[f(−·)] = (T_{σ(−·)} f)(−·)`. -/
theorem opFourierMultiplierL2_reflectionL2 {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ) (g : L2) :
    opFourierMultiplierL2 σ (reflectionL2 g) =
      reflectionL2 (opFourierMultiplierL2 (fun ξ => σ (-ξ)) g) := by
  rw [opFourierMultiplierL2_apply, opFourierMultiplierL2_apply, fourier_reflectionL2,
    opSymbolMulL2_reflectionL2 hσ, fourierInv_reflectionL2]

/-- **A Fourier multiplier on a Fourier transform**: `T_σ[𝓕f] = 𝓕[σ(−·) f]`. -/
theorem opFourierMultiplierL2_fourier {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ) (g : L2) :
    opFourierMultiplierL2 σ (𝓕 g) = 𝓕 (opSymbolMulL2 (fun ξ => σ (-ξ)) g) := by
  rw [opFourierMultiplierL2_apply, fourier_fourier_eq_reflectionL2, opSymbolMulL2_reflectionL2 hσ,
    fourierInv_eq_reflectionL2_fourier, fourier_reflectionL2, reflectionL2_reflectionL2]

/-- **A Fourier multiplier commutes with the `L²` derivative**: if
`t⁻¹(f(· + tw) − f) → f'` in `L²`, then `t⁻¹(T_σ f(· + tw) − T_σ f) → T_σ f'`. -/
theorem opFourierMultiplierL2_tendsto_diffQuot {σ : 𝔼 → F →L[ℂ] F} (hσ : IsL2Symbol σ)
    (w : 𝔼) {g g' : L2}
    (h : Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (translateL2 (-(t • w)) g - g)) (𝓝[≠] 0) (𝓝 g')) :
    Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (translateL2 (-(t • w)) (opFourierMultiplierL2 σ g) -
      opFourierMultiplierL2 σ g)) (𝓝[≠] 0) (𝓝 (opFourierMultiplierL2 σ g')) := by
  refine (((opFourierMultiplierL2 σ).continuous.tendsto g').comp h).congr fun t => ?_
  simp only [Function.comp_apply, map_smul, map_sub, opFourierMultiplierL2_translateL2 hσ]

/-! ## The Riesz transforms: translations, dilations, reflection -/

private theorem rieszL2Symbol_smul_of_pos (v : 𝔼) {t : ℝ} (ht : 0 < t) (ξ : 𝔼) :
    rieszL2Symbol 𝔼 v (t • ξ) = rieszL2Symbol 𝔼 v ξ := by
  simp only [rieszL2Symbol, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht.le,
    mul_div_mul_left _ _ ht.ne']

private theorem rieszL2Symbol_neg (v ξ : 𝔼) : rieszL2Symbol 𝔼 v (-ξ) = -rieszL2Symbol 𝔼 v ξ := by
  simp only [rieszL2Symbol, inner_neg_left, norm_neg, neg_div, Complex.ofReal_neg, mul_neg]

theorem isL2Symbol_rieszL2Symbol (v : 𝔼) :
    IsL2Symbol (fun ξ => rieszL2Symbol 𝔼 v ξ • (1 : ℂ →L[ℂ] ℂ)) :=
  isL2Symbol_smul_one (measurable_rieszL2Symbol v) (norm_rieszL2Symbol_le v)

/-- **The Riesz transforms commute with translations**. -/
theorem rieszTransformL2_translateL2 (v a : 𝔼) (g : L2ℂ) :
    rieszTransformL2 𝔼 v (translateL2 a g) = translateL2 a (rieszTransformL2 𝔼 v g) :=
  opFourierMultiplierL2_translateL2 (isL2Symbol_rieszL2Symbol v) a g

/-- **The Riesz transforms commute with dilations** by `a > 0`. -/
theorem rieszTransformL2_dilationL2 (v : 𝔼) {a : ℝ} (ha : 0 < a) (g : L2ℂ) :
    rieszTransformL2 𝔼 v (dilationL2 𝔼 ℂ ha g) = dilationL2 𝔼 ℂ ha (rieszTransformL2 𝔼 v g) :=
  opFourierMultiplierL2_dilationL2 (isL2Symbol_rieszL2Symbol v)
    (fun _ ht ξ => by simp only [rieszL2Symbol_smul_of_pos v ht]) ha g

private theorem fourierMultiplierL2_neg {σ : 𝔼 → ℂ} (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (g : L2ℂ) : fourierMultiplierL2 (fun ξ => -σ ξ) g = -fourierMultiplierL2 σ g := by
  have h := opFourierMultiplierL2_smul (-1) (isL2Symbol_smul_one hσ hC) g
  simp only [neg_one_smul, ← neg_smul] at h
  exact h

/-- **The Riesz transforms anticommute with the reflection**: `R_v[f(−·)] = −(R_v f)(−·)`. -/
theorem rieszTransformL2_reflectionL2 (v : 𝔼) (g : L2ℂ) :
    rieszTransformL2 𝔼 v (reflectionL2 g) = -reflectionL2 (rieszTransformL2 𝔼 v g) := by
  have h := opFourierMultiplierL2_reflectionL2 (isL2Symbol_rieszL2Symbol v) g
  simp only [rieszL2Symbol_neg] at h
  rw [rieszTransformL2, fourierMultiplierL2, h, ← map_neg]
  congr 1
  exact fourierMultiplierL2_neg (measurable_rieszL2Symbol v) (norm_rieszL2Symbol_le v) g

/-! ## Complex conjugation -/

/-- **The complex conjugation** `f ↦ f̄` on `L²(ℝⁿ; ℂ)`, conjugate-linear. -/
def conjL2 : L2ℂ →L⋆[ℂ] L2ℂ :=
  ContinuousLinearMap.compLpL 2 volume ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)

private theorem coeFn_conjL2 (g : L2ℂ) :
    (conjL2 g : 𝔼 → ℂ) =ᵐ[volume] fun x => starRingEnd ℂ (g x) :=
  ContinuousLinearMap.coeFn_compLp' _ g

/-- The conjugate of a Schwartz function. -/
private def schwartzConj : 𝓢(𝔼, ℂ) →L[ℝ] 𝓢(𝔼, ℂ) :=
  SchwartzMap.postcompCLM ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)

private theorem schwartzConj_apply (f : 𝓢(𝔼, ℂ)) (x : 𝔼) : schwartzConj f x = starRingEnd ℂ (f x) :=
  rfl

private theorem conjL2_toLp (f : 𝓢(𝔼, ℂ)) : conjL2 (f.toLp 2) = (schwartzConj f).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL2 (f.toLp 2), (schwartzConj f).coeFn_toLp 2 volume,
    f.coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, schwartzConj_apply]

private theorem fourier_schwartzConj_apply (f : 𝓢(𝔼, ℂ)) (ξ : 𝔼) :
    𝓕 (schwartzConj f) ξ = starRingEnd ℂ (𝓕 f (-ξ)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq',
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [schwartzConj_apply, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right]
  congr 2
  push_cast
  ring

/-- **The Fourier transform of a conjugate**: `𝓕[f̄](ξ) = conj 𝓕[f](−ξ)`. -/
theorem fourier_conjL2 (g : L2ℂ) : 𝓕 (conjL2 g) = conjL2 (reflectionL2 (𝓕 g)) := by
  refine eq_of_schwartz ((Lp.fourierTransformₗᵢ 𝔼 ℂ).continuous.comp conjL2.continuous)
    (conjL2.continuous.comp (reflectionL2.continuous.comp (Lp.fourierTransformₗᵢ 𝔼 ℂ).continuous))
    (fun f => ?_) g
  change 𝓕 (conjL2 (f.toLp 2)) = conjL2 (reflectionL2 (𝓕 (f.toLp 2)))
  rw [conjL2_toLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, reflectionL2_toLp,
    conjL2_toLp]
  congr 1
  ext ξ
  rw [fourier_schwartzConj_apply, schwartzConj_apply]
  rfl

/-- **Conjugating a Fourier multiplier**: `conj T_σ[f] = T_τ[f̄]` for `τ(ξ) = conj σ(−ξ)`. -/
theorem conjL2_fourierMultiplierL2 {σ τ : 𝔼 → ℂ} (hσ : Measurable σ) {C : ℝ}
    (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (hτ : Measurable τ) {C' : ℝ} (hC' : ∀ ξ, ‖τ ξ‖ ≤ C')
    (hστ : ∀ ξ, starRingEnd ℂ (σ (-ξ)) = τ ξ) (g : L2ℂ) :
    conjL2 (fourierMultiplierL2 σ g) = fourierMultiplierL2 τ (conjL2 g) := by
  refine (Lp.fourierTransformₗᵢ 𝔼 ℂ).injective ?_
  change 𝓕 (conjL2 (fourierMultiplierL2 σ g)) = 𝓕 (fourierMultiplierL2 τ (conjL2 g))
  rw [fourier_conjL2, fourierMultiplierL2, fourierMultiplierL2, fourier_opFourierMultiplierL2,
    fourier_opFourierMultiplierL2, fourier_conjL2]
  refine Lp.ext ?_
  have q := quasiMeasurePreserving_neg_euclidean (n := n)
  filter_upwards [coeFn_conjL2 (reflectionL2 (opSymbolMulL2 (fun ξ => σ ξ • (1 : ℂ →L[ℂ] ℂ))
      (𝓕 g))), coeFn_reflectionL2 (opSymbolMulL2 (fun ξ => σ ξ • (1 : ℂ →L[ℂ] ℂ)) (𝓕 g)),
    q.tendsto_ae.eventually (coeFn_opSymbolMulL2 (isL2Symbol_smul_one hσ hC) (𝓕 g)),
    coeFn_opSymbolMulL2 (isL2Symbol_smul_one hτ hC') (conjL2 (reflectionL2 (𝓕 g))),
    coeFn_conjL2 (reflectionL2 (𝓕 g)), coeFn_reflectionL2 (𝓕 g)] with ξ h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul, map_mul,
    hστ]

private theorem conj_rieszL2Symbol_neg (v ξ : 𝔼) :
    starRingEnd ℂ (rieszL2Symbol 𝔼 v (-ξ)) = rieszL2Symbol 𝔼 v ξ := by
  rw [rieszL2Symbol_neg]
  simp only [rieszL2Symbol, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- **The Riesz transforms are real**: `conj R_v[f] = R_v[f̄]`. -/
theorem conjL2_rieszTransformL2 (v : 𝔼) (g : L2ℂ) :
    conjL2 (rieszTransformL2 𝔼 v g) = rieszTransformL2 𝔼 v (conjL2 g) :=
  conjL2_fourierMultiplierL2 (measurable_rieszL2Symbol v) (norm_rieszL2Symbol_le v)
    (measurable_rieszL2Symbol v) (norm_rieszL2Symbol_le v) (conj_rieszL2Symbol_neg v) g

/-! ## The Hilbert operator of the line -/

private theorem lineHilbertL2_eq (v : 𝔼) (g : L2ℂ) :
    lineHilbertL2 𝔼 v g = Complex.I • rieszTransformL2 𝔼 v g := by
  rw [lineHilbertL2, rieszTransformL2, ← fourierMultiplierL2_const,
    fourierMultiplierL2_comp (σ := fun _ => Complex.I) measurable_const (C := 1)
      (fun _ => by simp) (measurable_rieszL2Symbol v) (norm_rieszL2Symbol_le v)]

/-- `conj H[f] = −H[f̄]` for `H = i𝓢`. -/
theorem conjL2_lineHilbertL2 (v : 𝔼) (g : L2ℂ) :
    conjL2 (lineHilbertL2 𝔼 v g) = -lineHilbertL2 𝔼 v (conjL2 g) := by
  rw [lineHilbertL2_eq, lineHilbertL2_eq, ContinuousLinearMap.map_smulₛₗ, conjL2_rieszTransformL2,
    Complex.conj_I, neg_smul]

/-- **The Hilbert formulae** [BDKD10, (6), (7)]: for an analytic signal `g`, `H[g] = g`, with
`u = Re g = ½(g + ḡ)` and `iv = i Im g = ½(g − ḡ)`: `H[u] = iv`, `H[iv] = u`, and
`g = (1 + H)[u] = (1 + H)[iv]`. -/
theorem lineHilbertL2_hilbert_formulae (v : 𝔼) {g : L2ℂ} (hg : lineHilbertL2 𝔼 v g = g) :
    lineHilbertL2 𝔼 v ((1 / 2 : ℂ) • (g + conjL2 g)) = (1 / 2 : ℂ) • (g - conjL2 g) ∧
      lineHilbertL2 𝔼 v ((1 / 2 : ℂ) • (g - conjL2 g)) = (1 / 2 : ℂ) • (g + conjL2 g) ∧
      g = (1 / 2 : ℂ) • (g + conjL2 g) + lineHilbertL2 𝔼 v ((1 / 2 : ℂ) • (g + conjL2 g)) ∧
      g = (1 / 2 : ℂ) • (g - conjL2 g) + lineHilbertL2 𝔼 v ((1 / 2 : ℂ) • (g - conjL2 g)) := by
  have hc : lineHilbertL2 𝔼 v (conjL2 g) = -conjL2 g := by
    have h := conjL2_lineHilbertL2 v g
    rw [hg] at h
    rw [← neg_neg (lineHilbertL2 𝔼 v (conjL2 g)), ← h]
  have h1 : lineHilbertL2 𝔼 v ((1 / 2 : ℂ) • (g + conjL2 g)) = (1 / 2 : ℂ) • (g - conjL2 g) := by
    rw [map_smul, map_add, hg, hc, sub_eq_add_neg]
  have h2 : lineHilbertL2 𝔼 v ((1 / 2 : ℂ) • (g - conjL2 g)) = (1 / 2 : ℂ) • (g + conjL2 g) := by
    rw [map_smul, map_sub, hg, hc, sub_neg_eq_add]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, ← smul_add, add_add_sub_cancel, ← two_smul ℂ g, smul_smul]; norm_num
  · rw [h2, ← smul_add, sub_add_add_cancel, ← two_smul ℂ g, smul_smul]; norm_num

private theorem I_mul_rieszL2Symbol (v ξ : 𝔼) :
    Complex.I * rieszL2Symbol 𝔼 v ξ = ((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ) := by
  rw [rieszL2Symbol, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

private theorem measurable_signSymbol (v : 𝔼) : Measurable fun ξ : 𝔼 => ((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ) := by
  simp only [← I_mul_rieszL2Symbol]
  exact measurable_const.mul (measurable_rieszL2Symbol v)

private theorem norm_signSymbol_le (v : 𝔼) (ξ : 𝔼) : ‖((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ)‖ ≤ ‖v‖ := by
  rw [← I_mul_rieszL2Symbol, norm_mul, Complex.norm_I, one_mul]
  exact norm_rieszL2Symbol_le v ξ

private theorem lineHilbertL2_eq_fourierMultiplierL2 (v : 𝔼) :
    lineHilbertL2 𝔼 v = fourierMultiplierL2 fun ξ => ((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ) := by
  simp only [lineHilbertL2, I_mul_rieszL2Symbol]

/-- **[BDKD10, (8)], the second formula**: `H[𝓕f] = −𝓕[sgn · f]`, `sgn ξ = ⟨ξ, v⟩/|ξ|`. -/
theorem lineHilbertL2_fourier (v : 𝔼) (g : L2ℂ) :
    lineHilbertL2 𝔼 v (𝓕 g) =
      -𝓕 (symbolMulL2 (fun ξ => ((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ)) g) := by
  have hs := isL2Symbol_smul_one (measurable_signSymbol v) (norm_signSymbol_le v)
  rw [lineHilbertL2_eq_fourierMultiplierL2, fourierMultiplierL2, opFourierMultiplierL2_fourier hs]
  simp only [inner_neg_left, norm_neg, neg_div, Complex.ofReal_neg]
  have e : (fun ξ : 𝔼 => -((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) =
      fun ξ => (-1 : ℂ) • (((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)) := by
    funext ξ; rw [smul_smul, neg_one_mul]
  rw [e, opSymbolMulL2_smul (-1) hs g, neg_one_smul]
  exact (Lp.fourierTransformₗᵢ 𝔼 ℂ).map_neg _

/-- **[BDKD10, (9)]**: the spectrum of an analytic signal, `H[g] = g`, is
`𝓕[g] = (1 + sgn ξ) 𝓕[u]`, `u = Re g`. -/
private theorem fourier_eq_of_lineHilbertL2_eq_self' (v : 𝔼) {g : L2ℂ} (hg : lineHilbertL2 𝔼 v g = g) :
    ((𝓕 g : L2ℂ) : 𝔼 → ℂ) =ᵐ[volume] fun ξ => (1 + ((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ)) *
      ((𝓕 ((1 / 2 : ℂ) • (g + conjL2 g)) : L2ℂ) : 𝔼 → ℂ) ξ := by
  set u := (1 / 2 : ℂ) • (g + conjL2 g)
  have hu : 𝓕 g = 𝓕 u + symbolMulL2 (fun ξ => ((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ)) (𝓕 u) := by
    conv_lhs => rw [(lineHilbertL2_hilbert_formulae v hg).2.2.1]
    rw [FourierAdd.fourier_add, lineHilbertL2_eq_fourierMultiplierL2, fourierMultiplierL2,
      fourier_opFourierMultiplierL2]
    rfl
  rw [hu]
  filter_upwards [Lp.coeFn_add (𝓕 u) (symbolMulL2 (fun ξ => ((⟪ξ, v⟫ / ‖ξ‖ : ℝ) : ℂ)) (𝓕 u)),
    coeFn_symbolMulL2 (measurable_signSymbol v) (norm_signSymbol_le v) (𝓕 u)] with ξ h1 h2
  rw [h1, Pi.add_apply, h2]
  ring

/-- **[BDKD10, (9)]** on the line: the spectrum of an analytic signal `g ∈ H₂(ℝ)` is causal,
`𝓕[g] = (1 + sgn ω)𝓕[u]`, i.e. `2𝓕[u]` for `ω > 0` and `0` for `ω < 0`, `u = Re g`. -/
theorem fourier_eq_of_lineHilbertL2_eq_self {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))}
    (hg : lineHilbertL2 (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace.single 0 1) g = g) :
    (((𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] fun ω => (1 + ((ω 0 / |ω 0| : ℝ) : ℂ)) *
      ((𝓕 ((1 / 2 : ℂ) • (g + conjL2 g)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) : EuclideanSpace ℝ (Fin 1) → ℂ) ω) ∧
    (∀ᵐ ω ∂volume, 0 < ω 0 → ((𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) : EuclideanSpace ℝ (Fin 1) → ℂ) ω =
      2 * ((𝓕 ((1 / 2 : ℂ) • (g + conjL2 g)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) : EuclideanSpace ℝ (Fin 1) → ℂ) ω) ∧
    ∀ᵐ ω ∂volume, ω 0 < 0 → ((𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) : EuclideanSpace ℝ (Fin 1) → ℂ) ω = 0 := by
  have hn : ∀ ω : EuclideanSpace ℝ (Fin 1), ‖ω‖ = |ω 0| := fun ω => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have h : ((𝓕 g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] fun ω => (1 + ((ω 0 / |ω 0| : ℝ) : ℂ)) *
      ((𝓕 ((1 / 2 : ℂ) • (g + conjL2 g)) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) : EuclideanSpace ℝ (Fin 1) → ℂ) ω := by
    filter_upwards [fourier_eq_of_lineHilbertL2_eq_self' _ hg] with ω hω
    rw [hω, hn, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  refine ⟨h, ?_, ?_⟩
  · filter_upwards [h] with ω hω hω0
    rw [hω, abs_of_pos hω0, div_self hω0.ne']
    norm_num
  · filter_upwards [h] with ω hω hω0
    rw [hω, abs_of_neg hω0, div_neg, div_self hω0.ne]
    norm_num

/-! ## Convolution kernels with bounded Fourier symbols -/

/-- **A tempered kernel with a bounded symbol acts on `L²`** ([BDKD10, (94)]): if `𝓕K` is a
measurable function `σ` with `|σ| ≤ C`, then the Fourier multiplier `T_σ` is the convolution
`K ∗ f` on Schwartz functions (almost everywhere), `‖T_σ g‖ ≤ C‖g‖` on `L²`, and `T_σ` commutes
with translations, and with the dilations by `a > 0` when `σ` is homogeneous of degree `0`. -/
theorem fourierMultiplierL2_temperedConvolve {σ : 𝔼 → ℂ} (hσ : Measurable σ) {C : ℝ}
    (hC : ∀ ξ, ‖σ ξ‖ ≤ C) {K : 𝓢'(𝔼, ℂ)} (hK : IsFunctionDist (𝓕 K) σ) :
    (∀ f : 𝓢(𝔼, ℂ), (fourierMultiplierL2 σ (f.toLp 2) : 𝔼 → ℂ) =ᵐ[volume] temperedConvolve K f) ∧
      (∀ g : L2ℂ, ‖fourierMultiplierL2 σ g‖ ≤ C * ‖g‖) ∧
      (∀ (a : 𝔼) (g : L2ℂ), fourierMultiplierL2 σ (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 σ g)) ∧
      ((∀ t : ℝ, 0 < t → ∀ ξ, σ (t • ξ) = σ ξ) → ∀ {a : ℝ} (ha : 0 < a) (g : L2ℂ),
        fourierMultiplierL2 σ (dilationL2 𝔼 ℂ ha g) = dilationL2 𝔼 ℂ ha (fourierMultiplierL2 σ g)) := by
  refine ⟨fun f => ?_, norm_fourierMultiplierL2_le hσ hC,
    fun a g => opFourierMultiplierL2_translateL2 (isL2Symbol_smul_one hσ hC) a g,
    fun hh _ ha g => opFourierMultiplierL2_dilationL2 (isL2Symbol_smul_one hσ hC)
      (fun t ht ξ => by simp only [hh t ht ξ]) ha g⟩
  have hFi : Integrable (𝓕 (f : 𝔼 → ℂ)) := by rw [← fourier_coe]; exact (𝓕 f).integrable
  have hF : Integrable (fun ξ => σ ξ * 𝓕 (f : 𝔼 → ℂ) ξ) :=
    hFi.bdd_mul hσ.aestronglyMeasurable (c := C) (Filter.Eventually.of_forall hC)
  have h2 : MemLp (𝓕 (f : 𝔼 → ℂ)) 2 volume := by rw [← fourier_coe]; exact (𝓕 f).memLp 2
  have hF2 : MemLp (fun ξ => σ ξ * 𝓕 (f : 𝔼 → ℂ) ξ) 2 volume :=
    h2.of_le_mul (c := C) (hσ.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by rw [norm_mul]; gcongr; exact hC ξ)
  have hM : symbolMulL2 σ (𝓕 (f.toLp 2)) = hF2.toLp _ := by
    rw [SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [coeFn_symbolMulL2 hσ hC ((𝓕 f).toLp 2), SchwartzMap.coeFn_toLp (𝓕 f) 2,
      hF2.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3, fourier_coe]
  rw [fourierMultiplierL2_apply, hM]
  filter_upwards [coeFn_fourierInv_toLp_ae_eq hF hF2] with y hy
  rw [hy, temperedConvolve_eq_fourierInv_of_isFunctionDist hK f y, fourier_coe]

/-- `𝓕⁻(f(a ·))(ξ) = a⁻ⁿ 𝓕⁻f(ξ/a)` for a Schwartz function, `a > 0`. -/
theorem fourierInv_schwartzDilation_apply {a : ℝ} (ha : 0 < a) (f : 𝓢(𝔼, ℂ)) (ξ : 𝔼) :
    𝓕⁻ (schwartzDilation 𝔼 ℂ a ha.ne' f : 𝔼 → ℂ) ξ =
      ((a ^ finrank ℝ 𝔼)⁻¹ : ℝ) • 𝓕⁻ (f : 𝔼 → ℂ) (a⁻¹ • ξ) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  have h := Measure.integral_comp_smul volume
    (fun x : 𝔼 => Real.fourierChar ⟪x, a⁻¹ • ξ⟫ • f x) a
  rw [abs_of_pos (by positivity)] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [schwartzDilation_apply, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-- **A kernel whose symbol is homogeneous of degree `q` is homogeneous of degree `−n − q`**: if
`𝓕K = σ` with `σ(tξ) = t^q σ(ξ)`, `t > 0`, then `⟨K, φ(a ·)⟩ = a^q ⟨K, φ⟩`, `a > 0`. -/
theorem apply_schwartzDilation_of_isFunctionDist_fourier {K : 𝓢'(𝔼, ℂ)} {σ : 𝔼 → ℂ}
    (hK : IsFunctionDist (𝓕 K) σ) {q : ℕ} (hσ : ∀ t : ℝ, 0 < t → ∀ ξ, σ (t • ξ) = t ^ q * σ ξ)
    {a : ℝ} (ha : 0 < a) (φ : 𝓢(𝔼, ℂ)) :
    K (schwartzDilation 𝔼 ℂ a ha.ne' φ) = (a : ℂ) ^ q * K φ := by
  have e : ∀ ψ : 𝓢(𝔼, ℂ), K ψ = ∫ ξ, σ ξ * 𝓕⁻ (ψ : 𝔼 → ℂ) ξ := fun ψ => by
    rw [← SchwartzMap.fourierInv_coe, ← (hK (𝓕⁻ ψ)).2, TemperedDistribution.fourier_apply,
      FourierTransform.fourier_fourierInv_eq]
  rw [e, e]
  simp only [fourierInv_schwartzDilation_apply ha]
  have h := Measure.integral_comp_smul volume
    (fun ξ : 𝔼 => σ ξ * ((a ^ finrank ℝ 𝔼)⁻¹ : ℝ) • 𝓕⁻ (φ : 𝔼 → ℂ) (a⁻¹ • ξ)) a
  have hpos : 0 < a ^ finrank ℝ 𝔼 := by positivity
  rw [abs_inv, abs_of_pos hpos] at h
  have h' : ∫ ξ, σ ξ * ((a ^ finrank ℝ 𝔼)⁻¹ : ℝ) • 𝓕⁻ (φ : 𝔼 → ℂ) (a⁻¹ • ξ) =
      (a ^ finrank ℝ 𝔼 : ℝ) • ∫ ξ, σ (a • ξ) * ((a ^ finrank ℝ 𝔼)⁻¹ : ℝ) •
        𝓕⁻ (φ : 𝔼 → ℂ) (a⁻¹ • a • ξ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  rw [h', ← integral_const_mul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, hσ a ha ξ, Complex.real_smul]
  have ha' : (a : ℂ) ^ finrank ℝ 𝔼 ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha.ne')
  push_cast
  field_simp

end ClassicalAnalysis
