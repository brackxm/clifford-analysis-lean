/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.ConvolutionKernelSymbols

/-!
# Fourier multipliers on `L²`, the Riesz transforms and the Hilbert transform of the line

On a finite-dimensional real inner product space `V`, with mathlib's `L²` Fourier transform
(`MeasureTheory.Lp.fourierTransformₗᵢ`, Plancherel's theorem), a bounded measurable symbol `σ`
defines the Fourier multiplier `T_σ = 𝓕⁻ ∘ (σ ·) ∘ 𝓕` on `L²(V; ℂ)` (`fourierMultiplierL2`):

* `norm_fourierMultiplierL2_le` — `‖T_σ f‖ ≤ C ‖f‖` for `|σ| ≤ C`;
* `fourierMultiplierL2_comp` — `T_σ T_τ = T_{στ}`; `fourierMultiplierL2_one_of_ae` — `T_σ = 1`
  when `σ = 1` almost everywhere; `sum_smul_fourierMultiplierL2_eq_smul` — `∑ᵢ cᵢ T_{σᵢ} = a`
  when `∑ᵢ cᵢ σᵢ = a` almost everywhere;
* `inner_fourierMultiplierL2` — `⟪T_σ f, g⟫ = ⟪f, T_{σ̄} g⟫`.

For the Riesz symbols `−i⟨ξ, v⟩/|ξ|` (`rieszL2Symbol`) this gives **the Riesz transforms on `L²`**
(`rieszTransformL2`, [BDKDE05b, §3]): bounded with norm at most `|v|`, skew-adjoint, commuting,
with `∑ᵢ R_{bᵢ}² = −1` for an orthonormal basis (`rieszTransformL2_properties`), and on Schwartz
functions the principal value convolutions `Γ((m + 1)/2)/π^{(m+1)/2} Pv ⟨x, v⟩/r^{m+1} ∗ f` of
[BDeS04c] (`rieszTransformL2_toLp`). On the line (`dim V = 1`, `|v| = 1`) the Hilbert operator
`H = i𝓗`, `𝓗 = (1/π) Pv(1/x) ∗`, is the multiplier `sgn ξ`: `H² = 1`, `H* = H`, `H` unitary
(`lineHilbertL2_properties`, [BDKDE05b, §1]).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap Module
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "L²" => Lp ℂ 2 (volume : Measure V)

/-! ## Multiplication by a bounded symbol -/

theorem memLp_symbol_mul {σ : V → ℂ} (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (g : L²) : MemLp (fun ξ => σ ξ * g ξ) 2 volume :=
  (Lp.memLp g).of_le_mul (c := C) (hσ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun ξ => by rw [norm_mul]; gcongr; exact hC ξ)

open scoped Classical in
/-- Multiplication by a measurable bounded symbol on `L²(V; ℂ)` (`0` for any other symbol). -/
def symbolMulL2 (σ : V → ℂ) : L² →L[ℂ] L² :=
  if h : Measurable σ ∧ ∃ C, ∀ ξ, ‖σ ξ‖ ≤ C then
    LinearMap.mkContinuous
      { toFun := fun g => (memLp_symbol_mul h.1 h.2.choose_spec g).toLp _
        map_add' := fun f g => by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_add f g] with ξ hξ
          rw [hξ, Pi.add_apply, Pi.add_apply, mul_add]
        map_smul' := fun c g => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ ?_
          filter_upwards [Lp.coeFn_smul c g] with ξ hξ
          rw [hξ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm] }
      h.2.choose fun g => by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [(memLp_symbol_mul h.1 h.2.choose_spec g).coeFn_toLp] with ξ hξ
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hξ, norm_mul]
        gcongr
        exact h.2.choose_spec ξ
  else 0

variable {σ τ : V → ℂ}

theorem coeFn_symbolMulL2 (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (g : L²) :
    (symbolMulL2 σ g : V → ℂ) =ᵐ[volume] fun ξ => σ ξ * g ξ := by
  have h : Measurable σ ∧ ∃ C, ∀ ξ, ‖σ ξ‖ ≤ C := ⟨hσ, C, hC⟩
  unfold symbolMulL2
  split_ifs
  exact (memLp_symbol_mul h.1 h.2.choose_spec g).coeFn_toLp

theorem norm_symbolMulL2_le (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (g : L²) :
    ‖symbolMulL2 σ g‖ ≤ C * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_symbolMulL2 hσ hC g] with ξ hξ
  rw [hξ, norm_mul]
  gcongr
  exact hC ξ

theorem symbolMulL2_comp (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (hτ : Measurable τ) {D : ℝ} (hD : ∀ ξ, ‖τ ξ‖ ≤ D) (g : L²) :
    symbolMulL2 σ (symbolMulL2 τ g) = symbolMulL2 (fun ξ => σ ξ * τ ξ) g := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hστ : ∀ ξ, ‖σ ξ * τ ξ‖ ≤ C * D := fun ξ => by
    rw [norm_mul]; exact mul_le_mul (hC ξ) (hD ξ) (norm_nonneg _) hC0
  have hm : Measurable (fun ξ => σ ξ * τ ξ) := hσ.mul hτ
  refine Lp.ext ?_
  filter_upwards [coeFn_symbolMulL2 hσ hC (symbolMulL2 τ g), coeFn_symbolMulL2 hτ hD g,
    coeFn_symbolMulL2 hm hστ g] with ξ h1 h2 h3
  rw [h1, h2, h3, mul_assoc]

theorem symbolMulL2_congr_ae (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (hτ : Measurable τ) {D : ℝ} (hD : ∀ ξ, ‖τ ξ‖ ≤ D) (h : σ =ᵐ[volume] τ) (g : L²) :
    symbolMulL2 σ g = symbolMulL2 τ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_symbolMulL2 hσ hC g, coeFn_symbolMulL2 hτ hD g, h] with ξ h1 h2 h3
  rw [h1, h2, h3]

theorem symbolMulL2_one (g : L²) : symbolMulL2 (fun _ : V => (1 : ℂ)) g = g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_symbolMulL2 (σ := fun _ : V => (1 : ℂ)) measurable_const (C := 1)
    (fun _ => by norm_num) g] with ξ h
  rw [h, one_mul]

theorem inner_symbolMulL2 (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (f g : L²) :
    ⟪symbolMulL2 σ f, g⟫ = ⟪f, symbolMulL2 (fun ξ => starRingEnd ℂ (σ ξ)) g⟫ := by
  have hC' : ∀ ξ, ‖starRingEnd ℂ (σ ξ)‖ ≤ C := fun ξ => by rw [Complex.norm_conj]; exact hC ξ
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hm : Measurable (fun ξ => starRingEnd ℂ (σ ξ)) := Complex.continuous_conj.measurable.comp hσ
  filter_upwards [coeFn_symbolMulL2 hσ hC f, coeFn_symbolMulL2 hm hC' g] with ξ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  ring

/-! ## Fourier multipliers -/

variable (σ) in
/-- **The Fourier multiplier** `T_σ = 𝓕⁻ ∘ (σ ·) ∘ 𝓕` on `L²(V; ℂ)`. -/
def fourierMultiplierL2 : L² →L[ℂ] L² :=
  ((Lp.fourierTransformₗᵢ V ℂ).symm : L² →L[ℂ] L²) ∘L symbolMulL2 σ ∘L
    ((Lp.fourierTransformₗᵢ V ℂ) : L² →L[ℂ] L²)

theorem fourierMultiplierL2_apply (f : L²) :
    fourierMultiplierL2 σ f = 𝓕⁻ (symbolMulL2 σ (𝓕 f)) :=
  rfl

theorem norm_fourierMultiplierL2_le (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (f : L²) :
    ‖fourierMultiplierL2 σ f‖ ≤ C * ‖f‖ := by
  rw [fourierMultiplierL2_apply]
  have h := norm_symbolMulL2_le hσ hC (𝓕 f)
  rw [Lp.norm_fourier_eq] at h
  change ‖(Lp.fourierTransformₗᵢ V ℂ).symm _‖ ≤ _
  rwa [LinearIsometryEquiv.norm_map]

theorem fourierMultiplierL2_comp (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (hτ : Measurable τ) {D : ℝ} (hD : ∀ ξ, ‖τ ξ‖ ≤ D) (f : L²) :
    fourierMultiplierL2 σ (fourierMultiplierL2 τ f) =
      fourierMultiplierL2 (fun ξ => σ ξ * τ ξ) f := by
  simp only [fourierMultiplierL2_apply]
  rw [show 𝓕 (𝓕⁻ (symbolMulL2 τ (𝓕 f))) = symbolMulL2 τ (𝓕 f) from
    (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _, symbolMulL2_comp hσ hC hτ hD]

theorem fourierMultiplierL2_one_of_ae (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (h : σ =ᵐ[volume] fun _ => 1) (f : L²) : fourierMultiplierL2 σ f = f := by
  rw [fourierMultiplierL2_apply, symbolMulL2_congr_ae hσ hC measurable_const (D := 1)
    (fun _ => by norm_num) h, symbolMulL2_one]
  exact (Lp.fourierTransformₗᵢ V ℂ).symm_apply_apply f

theorem inner_fourierMultiplierL2 (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (f g : L²) :
    ⟪fourierMultiplierL2 σ f, g⟫ =
      ⟪f, fourierMultiplierL2 (fun ξ => starRingEnd ℂ (σ ξ)) g⟫ := by
  simp only [fourierMultiplierL2_apply]
  set Φ := Lp.fourierTransformₗᵢ V ℂ
  have e1 : ⟪𝓕⁻ (symbolMulL2 σ (𝓕 f)), g⟫ = ⟪symbolMulL2 σ (𝓕 f), 𝓕 g⟫ := by
    rw [← Lp.inner_fourier_eq]
    congr 1
    exact Φ.apply_symm_apply _
  have e2 : ⟪f, 𝓕⁻ (symbolMulL2 (fun ξ => starRingEnd ℂ (σ ξ)) (𝓕 g))⟫ =
      ⟪𝓕 f, symbolMulL2 (fun ξ => starRingEnd ℂ (σ ξ)) (𝓕 g)⟫ := by
    rw [← Lp.inner_fourier_eq]
    congr 1
    exact Φ.apply_symm_apply _
  rw [e1, e2, inner_symbolMulL2 hσ hC]

/-! ## The Riesz transforms on `L²` -/

variable (V) in
/-- The Riesz symbol `−i⟨ξ, v⟩/|ξ|`. -/
def rieszL2Symbol (v : V) (ξ : V) : ℂ := -Complex.I * ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)

omit [FiniteDimensional ℝ V] in
theorem measurable_rieszL2Symbol (v : V) : Measurable (rieszL2Symbol V v) := by
  unfold rieszL2Symbol
  have : Measurable fun ξ : V => ⟪ξ, v⟫_ℝ / ‖ξ‖ :=
    (continuous_id.inner continuous_const).measurable.div continuous_norm.measurable
  exact measurable_const.mul (Complex.measurable_ofReal.comp this)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_rieszL2Symbol_le (v : V) (ξ : V) : ‖rieszL2Symbol V v ξ‖ ≤ ‖v‖ := by
  rw [rieszL2Symbol, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · rw [abs_div, abs_norm, div_le_iff₀ (norm_pos_iff.2 hξ)]
    calc |⟪ξ, v⟫_ℝ| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
      _ = ‖v‖ * ‖ξ‖ := mul_comm _ _

variable (V) in
/-- **The Riesz transform** `R_v = T_{−i⟨ξ, v⟩/|ξ|}` on `L²(V; ℂ)`. -/
def rieszTransformL2 (v : V) : L² →L[ℂ] L² := fourierMultiplierL2 (rieszL2Symbol V v)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem rieszL2Symbol_conj (v ξ : V) :
    starRingEnd ℂ (rieszL2Symbol V v ξ) = -rieszL2Symbol V v ξ := by
  simp [rieszL2Symbol, Complex.conj_ofReal]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sum_rieszSymbol_mul_self {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {ξ : V}
    (hξ : ξ ≠ 0) : ∑ i, rieszL2Symbol V (b i) ξ * rieszL2Symbol V (b i) ξ = -1 := by
  have hs : ∑ i, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right ξ]
    simp [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hn : (‖ξ‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hξ
  simp only [rieszL2Symbol]
  have : ∀ i, -Complex.I * ((⟪ξ, b i⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * (-Complex.I * ((⟪ξ, b i⟫_ℝ / ‖ξ‖ : ℝ) : ℂ))
      = -(((⟪ξ, b i⟫_ℝ ^ 2 / ‖ξ‖ ^ 2 : ℝ)) : ℂ) := fun i => by
    push_cast
    rw [show -Complex.I * (↑⟪ξ, b i⟫_ℝ / ↑‖ξ‖) * (-Complex.I * (↑⟪ξ, b i⟫_ℝ / ↑‖ξ‖)) =
      Complex.I ^ 2 * ((↑⟪ξ, b i⟫_ℝ) ^ 2 / (↑‖ξ‖) ^ 2) by ring, Complex.I_sq]
    ring
  simp only [this]
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.sum_div, hs, div_self (pow_ne_zero _ hn),
    Complex.ofReal_one]

/-- `T_c = c` for a constant symbol. -/
theorem fourierMultiplierL2_const (c : ℂ) (f : L²) :
    fourierMultiplierL2 (fun _ : V => c) f = c • f := by
  have hm : ∀ u : L², symbolMulL2 (fun _ : V => c) u = c • u := fun u => by
    refine Lp.ext ?_
    filter_upwards [coeFn_symbolMulL2 (σ := fun _ : V => c) measurable_const (C := ‖c‖)
      (fun _ => le_rfl) u, Lp.coeFn_smul c u] with ξ h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul]
  rw [fourierMultiplierL2_apply, hm]
  change (Lp.fourierTransformₗᵢ V ℂ).symm (c • (Lp.fourierTransformₗᵢ V ℂ) f) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]

/-- **A purely imaginary symbol gives a skew-adjoint multiplier**: `T_σ* = −T_σ` when
`σ̄ = −σ`. -/
theorem inner_fourierMultiplierL2_of_conj_eq_neg (hσ : Measurable σ) {C : ℝ}
    (hC : ∀ ξ, ‖σ ξ‖ ≤ C) (hconj : ∀ ξ, starRingEnd ℂ (σ ξ) = -σ ξ) (f g : L²) :
    ⟪fourierMultiplierL2 σ f, g⟫ = -⟪f, fourierMultiplierL2 σ g⟫ := by
  rw [inner_fourierMultiplierL2 hσ hC]
  simp only [hconj]
  have hneg : fourierMultiplierL2 (fun ξ => -σ ξ) g = -fourierMultiplierL2 σ g := by
    have := fourierMultiplierL2_comp (σ := fun _ => (-1 : ℂ)) (τ := σ)
      measurable_const (C := 1) (fun _ => by norm_num) hσ hC g
    simp only [neg_one_mul] at this
    rw [← this, fourierMultiplierL2_const, neg_one_smul]
  rw [hneg, inner_neg_right]

/-- **Fourier multipliers commute**: `T_σ T_τ = T_τ T_σ`. -/
theorem fourierMultiplierL2_comm (hσ : Measurable σ) {C : ℝ} (hC : ∀ ξ, ‖σ ξ‖ ≤ C)
    (hτ : Measurable τ) {C' : ℝ} (hC' : ∀ ξ, ‖τ ξ‖ ≤ C') (f : L²) :
    fourierMultiplierL2 σ (fourierMultiplierL2 τ f) =
      fourierMultiplierL2 τ (fourierMultiplierL2 σ f) := by
  rw [fourierMultiplierL2_comp hσ hC hτ hC', fourierMultiplierL2_comp hτ hC' hσ hC]
  simp only [mul_comm]

/-- **A combination of Fourier multipliers whose symbols combine to a constant**:
`∑ᵢ cᵢ T_{σᵢ} = a` when `∑ᵢ cᵢ σᵢ = a` almost everywhere. -/
theorem sum_smul_fourierMultiplierL2_eq_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    {σ : ι → V → ℂ} (hσ : ∀ i, Measurable (σ i)) {C : ι → ℝ} (hC : ∀ i ξ, ‖σ i ξ‖ ≤ C i)
    {a : ℂ} (h : ∀ᵐ ξ ∂(volume : Measure V), ∑ i ∈ s, c i * σ i ξ = a) (f : L²) :
    ∑ i ∈ s, c i • fourierMultiplierL2 (σ i) f = a • f := by
  set Φ := Lp.fourierTransformₗᵢ V ℂ
  have hsum : ∑ i ∈ s, c i • symbolMulL2 (σ i) (Φ f) = a • Φ f := by
    refine Lp.ext ?_
    have hall : ∀ᵐ ξ ∂(volume : Measure V), ∀ i ∈ s,
        (⇑(c i • symbolMulL2 (σ i) (Φ f))) ξ = c i * σ i ξ * (Φ f : V → ℂ) ξ := by
      refine (Filter.eventually_all_finset s).2 fun i _ => ?_
      filter_upwards [Lp.coeFn_smul (c i) (symbolMulL2 (σ i) (Φ f)),
        coeFn_symbolMulL2 (hσ i) (hC i) (Φ f)] with ξ h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_assoc]
    filter_upwards [Lp.coeFn_finsetSum (μ := (volume : Measure V)) (p := 2) s
      (fun i => c i • symbolMulL2 (σ i) (Φ f)), hall, h, Lp.coeFn_smul a (Φ f)]
      with ξ h1 h2 h3 h4
    rw [h1, Finset.sum_apply, h4, Pi.smul_apply, smul_eq_mul, ← h3, Finset.sum_mul]
    exact Finset.sum_congr rfl h2
  have hmap : ∑ i ∈ s, c i • fourierMultiplierL2 (σ i) f =
      Φ.symm (∑ i ∈ s, c i • symbolMulL2 (σ i) (Φ f)) := by
    simp only [map_sum, map_smul]
    rfl
  rw [hmap, hsum, map_smul, LinearIsometryEquiv.symm_apply_apply]

/-- **The Riesz transforms on `L²`** [BDKDE05b, §3]: `‖R_v f‖ ≤ |v| ‖f‖`, `R_v* = −R_v`,
`R_v R_w = R_w R_v`, and `∑ᵢ R_{bᵢ}² = −1` for an orthonormal basis `b`, `dim V ≥ 1`. -/
theorem rieszTransformL2_properties [Nontrivial V] :
    (∀ (v : V) (f : L²), ‖rieszTransformL2 V v f‖ ≤ ‖v‖ * ‖f‖) ∧
      (∀ (v : V) (f g : L²), ⟪rieszTransformL2 V v f, g⟫ = -⟪f, rieszTransformL2 V v g⟫) ∧
      (∀ (v w : V) (f : L²), rieszTransformL2 V v (rieszTransformL2 V w f) =
        rieszTransformL2 V w (rieszTransformL2 V v f)) ∧
      ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (f : L²),
        ∑ i, rieszTransformL2 V (b i) (rieszTransformL2 V (b i) f) = -f := by
  refine ⟨fun v f => norm_fourierMultiplierL2_le (measurable_rieszL2Symbol v)
    (norm_rieszL2Symbol_le v) f, fun v f g => ?_, fun v w f => ?_, fun b f => ?_⟩
  · exact inner_fourierMultiplierL2_of_conj_eq_neg (measurable_rieszL2Symbol v)
      (norm_rieszL2Symbol_le v) (rieszL2Symbol_conj v) f g
  · exact fourierMultiplierL2_comm (measurable_rieszL2Symbol v) (norm_rieszL2Symbol_le v)
      (measurable_rieszL2Symbol w) (norm_rieszL2Symbol_le w) f
  · have hcomp : ∀ i, rieszTransformL2 V (b i) (rieszTransformL2 V (b i) f) =
        fourierMultiplierL2 (fun ξ => rieszL2Symbol V (b i) ξ * rieszL2Symbol V (b i) ξ) f :=
      fun i => fourierMultiplierL2_comp (measurable_rieszL2Symbol _) (norm_rieszL2Symbol_le _)
        (measurable_rieszL2Symbol _) (norm_rieszL2Symbol_le _) f
    have h := sum_smul_fourierMultiplierL2_eq_smul Finset.univ (fun _ => 1)
      (σ := fun i ξ => rieszL2Symbol V (b i) ξ * rieszL2Symbol V (b i) ξ)
      (fun i => (measurable_rieszL2Symbol _).mul (measurable_rieszL2Symbol _))
      (fun i ξ => (norm_mul_le _ _).trans (mul_le_mul (norm_rieszL2Symbol_le _ _)
        (norm_rieszL2Symbol_le _ _) (norm_nonneg _) (norm_nonneg _)))
      (a := -1) ((Measure.ae_ne volume 0).mono fun ξ hξ => by
        simpa only [one_mul] using sum_rieszSymbol_mul_self b hξ) f
    simpa only [hcomp, one_smul, neg_one_smul] using h

/-- **The Riesz transforms on Schwartz functions** [BDeS04c], `dim V ≥ 1`: `R_v f` is the principal
value convolution `Γ((m + 1)/2)/π^{(m+1)/2} Pv ⟨x, v⟩/r^{m+1} ∗ f`, `m = dim V`, almost
everywhere. -/
theorem rieszTransformL2_toLp [Nontrivial V] (v : V) (f : 𝓢(V, ℂ)) :
    (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
      temperedConvolve (((Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y := by
  set σ := rieszL2Symbol V v
  have hσ := measurable_rieszL2Symbol v
  have hC := norm_rieszL2Symbol_le v
  have hFi : Integrable (𝓕 (f : V → ℂ)) := by rw [← fourier_coe]; exact (𝓕 f).integrable
  have hF : Integrable (fun ξ => σ ξ * 𝓕 (f : V → ℂ) ξ) :=
    hFi.bdd_mul hσ.aestronglyMeasurable (c := ‖v‖) (Filter.Eventually.of_forall hC)
  have hF2 : MemLp (fun ξ => σ ξ * 𝓕 (f : V → ℂ) ξ) 2 volume := by
    have h2 : MemLp (𝓕 (f : V → ℂ)) 2 volume := by
      rw [← fourier_coe]; exact (𝓕 f).memLp 2
    exact h2.of_le_mul (c := ‖v‖) (hσ.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by rw [norm_mul]; gcongr; exact hC ξ)
  have hM : symbolMulL2 σ (𝓕 (f.toLp 2)) = hF2.toLp _ := by
    rw [SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [coeFn_symbolMulL2 hσ hC ((𝓕 f).toLp 2), SchwartzMap.coeFn_toLp (𝓕 f) 2,
      hF2.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3, fourier_coe]
  rw [rieszTransformL2, fourierMultiplierL2_apply, hM]
  filter_upwards [coeFn_fourierInv_toLp_ae_eq hF hF2] with y hy
  rw [hy, temperedConvolve_riesz v f y]
  rfl

variable (V) in
/-- **The Hilbert operator of the line** `H = i𝓗` [BDKDE05b, §1], `dim V = 1`, `|v| = 1`: the
multiplier `i · (−i⟨ξ, v⟩/|ξ|) = sgn ξ`. -/
def lineHilbertL2 (v : V) : L² →L[ℂ] L² :=
  fourierMultiplierL2 fun ξ => Complex.I * rieszL2Symbol V v ξ

/-- **The Hilbert operator of the line** [BDKDE05b, §1], `dim V = 1`, `|v| = 1`: `H = i𝓗` with
`𝓗 = (1/π) Pv(1/x) ∗` the Hilbert transform on Schwartz functions, `H² = 1`, `H* = H`, and `H` is
unitary on `L²`. -/
theorem lineHilbertL2_properties (hV : finrank ℝ V = 1) {v : V} (hv : ‖v‖ = 1) :
    (∀ f : L², lineHilbertL2 V v f = Complex.I • rieszTransformL2 V v f) ∧
      (∀ f : 𝓢(V, ℂ), (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
        temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar V v (-1)) f y) ∧
      (∀ f : L², lineHilbertL2 V v (lineHilbertL2 V v f) = f) ∧
      (∀ f g : L², ⟪lineHilbertL2 V v f, g⟫ = ⟪f, lineHilbertL2 V v g⟫) ∧
      ∀ f : L², ‖lineHilbertL2 V v f‖ = ‖f‖ := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have : Nontrivial V := ⟨⟨v, 0, hv0⟩⟩
  set τ : V → ℂ := fun ξ => Complex.I * rieszL2Symbol V v ξ
  have hτm : Measurable τ := measurable_const.mul (measurable_rieszL2Symbol v)
  have hτC : ∀ ξ, ‖τ ξ‖ ≤ 1 := fun ξ => by
    simp only [τ, norm_mul, Complex.norm_I, one_mul]
    exact (norm_rieszL2Symbol_le v ξ).trans hv.le
  have hτconj : ∀ ξ, starRingEnd ℂ (τ ξ) = τ ξ := fun ξ => by
    simp only [τ, map_mul, Complex.conj_I, rieszL2Symbol_conj]; ring
  have hτsq : (fun ξ => τ ξ * τ ξ) =ᵐ[volume] fun _ => (1 : ℂ) := by
    have h0 : ∀ᵐ ξ ∂(volume : Measure V), ξ ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [h0] with ξ hξ
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 hV ξ
    have hc : c ≠ 0 := fun h => hξ (by simp [h])
    simp only [τ, rieszL2Symbol, inner_smul_left, real_inner_self_eq_norm_sq, hv, norm_smul,
      Real.norm_eq_abs, RCLike.conj_to_real]
    have : c * 1 ^ 2 / (|c| * 1) * (c * 1 ^ 2 / (|c| * 1)) = 1 := by
      rw [one_pow, mul_one, mul_one, ← sq, div_pow, sq_abs, div_self (pow_ne_zero 2 hc)]
    rw [show Complex.I * (-Complex.I * ((c * 1 ^ 2 / (|c| * 1) : ℝ) : ℂ)) *
        (Complex.I * (-Complex.I * ((c * 1 ^ 2 / (|c| * 1) : ℝ) : ℂ))) =
        (Complex.I * Complex.I) ^ 2 * ((c * 1 ^ 2 / (|c| * 1) * (c * 1 ^ 2 / (|c| * 1)) : ℝ) : ℂ) by
      push_cast; ring, this, Complex.I_mul_I]
    norm_num
  have hinv : ∀ f : L², lineHilbertL2 V v (lineHilbertL2 V v f) = f := fun f => by
    have hm : Measurable (fun ξ => τ ξ * τ ξ) := hτm.mul hτm
    rw [lineHilbertL2, fourierMultiplierL2_comp hτm hτC hτm hτC,
      fourierMultiplierL2_one_of_ae hm (C := 1 * 1)
        (fun ξ => by rw [norm_mul]; exact mul_le_mul (hτC ξ) (hτC ξ) (norm_nonneg _) zero_le_one)
        hτsq]
  have hsa : ∀ f g : L², ⟪lineHilbertL2 V v f, g⟫ = ⟪f, lineHilbertL2 V v g⟫ := fun f g => by
    rw [lineHilbertL2, inner_fourierMultiplierL2 hτm hτC]
    simp only [hτconj]
    rfl
  refine ⟨fun f => ?_, fun f => ?_, hinv, hsa, fun f => ?_⟩
  · rw [lineHilbertL2, rieszTransformL2, ← fourierMultiplierL2_const,
      fourierMultiplierL2_comp (σ := fun _ => Complex.I) measurable_const (C := 1)
        (fun _ => by simp) (measurable_rieszL2Symbol v) (norm_rieszL2Symbol_le v)]
  · have h := rieszTransformL2_toLp v f
    have hc : Real.Gamma ((finrank ℝ V + 1) / 2) / Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) =
        1 / Real.pi := by
      rw [hV]; norm_num
    rw [hc, hV, Nat.cast_one] at h
    exact h
  · have h1 : ⟪lineHilbertL2 V v f, lineHilbertL2 V v f⟫ = ⟪f, f⟫ := by rw [hsa, hinv]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖lineHilbertL2 V v f‖ ^ 2 = ‖f‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- **The Cauchy kernel of the upper half plane** [BDKDE05b, §1]: for `y > 0` and `a = x − t`,
`−1/(2πi(a + iy)) = ½ (1/π) y/(a² + y²) + (i/2) (1/π) a/(a² + y²)`, the Poisson kernel and its
conjugate, so that `C[f] = ½P[f] + (i/2)P[𝓗f]` at the level of kernels. -/
theorem neg_inv_two_pi_I_mul_eq {a y : ℝ} (hy : 0 < y) :
    -1 / (2 * Real.pi * Complex.I * (a + y * Complex.I)) =
      (1 / 2 : ℂ) * ((y / (Real.pi * (a ^ 2 + y ^ 2)) : ℝ) : ℂ) +
        (Complex.I / 2) * ((a / (Real.pi * (a ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : (0 : ℝ) < a ^ 2 + y ^ 2 := by positivity
  have hs' : ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hs.ne'
  have hw : ((a : ℂ) + y * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hy.ne' this
  push_cast
  rw [div_eq_iff (by simp [hpi, hw, Complex.I_ne_zero])]
  field_simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI, neg_one_mul]
  ring_nf
  rw [hI3, hI]
  ring

end ClassicalAnalysis
