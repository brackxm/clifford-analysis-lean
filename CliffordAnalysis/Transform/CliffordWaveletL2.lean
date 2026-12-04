/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordWaveletTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The continuous wavelet transform on `L²(ℝᵐ; ℂ_m)`

For an admissible mother wavelet `ψ ∈ 𝓢(ℝᵐ; ℂ_m)` with constant `C > 0`, the transform
`T_ψ f(a, b) = ∫ (ψ^{a,b})† f` of `Transform/CliffordWaveletTransform.lean` on the space

`L²((0, ∞) × ℝᵐ, C^{−1} a^{−(m+1)} da db)`   (`cliffordWaveletMeasure m C`):

* `cliffordWaveletL2` — **the transform as a linear isometry** `L²(ℝᵐ; ℂ_m) → L²((0, ∞) × ℝᵐ, C^{−1}
  a^{−(m+1)})`, the extension by density of the transform of Schwartz signals, which is given by the
  integral `∫ (ψ^{a,b})† f` for every `f ∈ L²` (`cliffordWaveletL2_ae_eq`);
* `cliffordWaveletTransform_eq_sum_inner` — the integral in terms of `L²` inner products,
  `T_ψ f(a, b) = ∑_B ⟨ψ^{a,b} e_B, f⟩ e_B`;
* `integral_cliffordPairingC_cliffordWaveletL2` — the `ℂ_m`-valued Parseval formula
  `∫ (T_ψ g)† T_ψ f = ∫ g† f` for `g ∈ 𝓢`, `f ∈ L²`;
* `isClosed_range_cliffordWaveletL2` — the image is closed;
* `cliffordWaveletL2_mem_range_iff` — **the reproducing kernel**: `F ∈ L²` is a transform iff
  `F(a, b) = ∫ K(a, b; ã, b̃)† F(ã, b̃)` for almost every `(a, b)`, `K(a, b; ã, b̃) = T_ψ ψ^{a,b}(ã, b̃)`;
* `exists_not_mem_range_cliffordWaveletL2` — the transform is not onto: every transform of a signal in
  `L²` is continuous on `(0, ∞) × ℝᵐ`, an indicator is not.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap FourierTransform Module Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-! ## The measure `C^{−1} a^{−(m+1)} da db` -/

variable (m) in
/-- The density `a ↦ C^{−1} a^{−(m+1)}` on `(0, ∞)`. -/
def cliffordWaveletDensity (C : ℝ) (a : ℝ) : ℝ≥0 := Real.toNNReal (C⁻¹ * (a ^ (m + 1))⁻¹)

theorem measurable_cliffordWaveletDensity (C : ℝ) : Measurable (cliffordWaveletDensity m C) :=
  measurable_real_toNNReal.comp (measurable_const.mul (measurable_id.pow_const _).inv)

variable (m) in
/-- **The measure** `C^{−1} a^{−(m+1)} da db` on `(0, ∞) × ℝᵐ` of the source's
`L²(ℝ₊ × ℝᵐ, C^{−1} a^{−(m+1)})`. -/
def cliffordWaveletMeasure (C : ℝ) : Measure (ℝ × E) :=
  ((volume.restrict (Set.Ioi 0)).withDensity fun a => (cliffordWaveletDensity m C a : ℝ≥0∞)).prod volume

theorem cliffordWaveletMeasure_eq (C : ℝ) :
    cliffordWaveletMeasure m C = ((volume.restrict (Set.Ioi 0)).prod volume).withDensity
      fun p : ℝ × E => (cliffordWaveletDensity m C p.1 : ℝ≥0∞) :=
  prod_withDensity_left (measurable_cliffordWaveletDensity C).coe_nnreal_ennreal

instance (C : ℝ) : SFinite (cliffordWaveletMeasure m C) := by
  rw [cliffordWaveletMeasure]; infer_instance

/-- The density is `C^{−1} a^{−(m+1)}` for `a > 0`, `C > 0`. -/
theorem coe_cliffordWaveletDensity {C : ℝ} (hC : 0 < C) {a : ℝ} (ha : 0 < a) :
    (cliffordWaveletDensity m C a : ℝ) = C⁻¹ * (a ^ (m + 1))⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

/-- **`∫ G d(C^{−1} a^{−(m+1)} da db) = ∫∫ C^{−1} a^{−(m+1)} G(a, b) da db`**, for any `G`. -/
theorem integral_cliffordWaveletMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ}
    (hC : 0 < C) (G : ℝ × E → F) :
    ∫ p, G p ∂cliffordWaveletMeasure m C =
      ∫ p, (C⁻¹ * (p.1 ^ (m + 1))⁻¹) • G p ∂((volume.restrict (Set.Ioi 0)).prod volume) := by
  rw [cliffordWaveletMeasure_eq, integral_withDensity_eq_integral_smul
    (f := fun p : ℝ × E => cliffordWaveletDensity m C p.1) ((measurable_cliffordWaveletDensity C).comp measurable_fst)]
  refine integral_congr_ae (ae_pos_fst.mono fun p hp => ?_)
  dsimp only
  rw [NNReal.smul_def, coe_cliffordWaveletDensity hC hp]

theorem integrable_cliffordWaveletMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ}
    (hC : 0 < C) {G : ℝ × E → F} :
    Integrable G (cliffordWaveletMeasure m C) ↔
      Integrable (fun p => (C⁻¹ * (p.1 ^ (m + 1))⁻¹) • G p) ((volume.restrict (Set.Ioi 0)).prod volume) := by
  rw [cliffordWaveletMeasure_eq, integrable_withDensity_iff_integrable_smul
    (f := fun p : ℝ × E => cliffordWaveletDensity m C p.1) ((measurable_cliffordWaveletDensity C).comp measurable_fst)]
  refine integrable_congr (ae_pos_fst.mono fun p hp => ?_)
  dsimp only
  rw [NNReal.smul_def, coe_cliffordWaveletDensity hC hp]

/-! ## The transform of Schwartz signals in `L²` -/

/-- `‖F‖² = ∫ |F|²` in `L²`. -/
theorem norm_sq_eq_integral_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (F : Lp V 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℂ) F F
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ∫ x, ⟪F x, F x⟫_ℂ ∂μ = ((∫ x, ‖F x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h2] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

/-- **The transform of a Schwartz signal is in `L²((0, ∞) × ℝᵐ, C^{−1} a^{−(m+1)})`**. -/
theorem memLp_cliffordWaveletTransform {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C)
    (f : 𝓢(E, V)) :
    MemLp (fun p : ℝ × E => cliffordWaveletTransform ψ f p.1 p.2) 2 (cliffordWaveletMeasure m C) := by
  refine (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_cliffordWaveletTransform ψ f.continuous.measurable).aestronglyMeasurable).2 ?_
  rw [integrable_cliffordWaveletMeasure_iff hC]
  have h := (integrable_inv_mul_norm_sq_cliffordWaveletTransform hm hψ f).const_mul C⁻¹
  refine h.congr (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [smul_eq_mul]
  ring

/-- `∫ |T_ψ f|² d(C^{−1} a^{−(m+1)} da db) = ∫ |f|²` for a Schwartz signal. -/
theorem integral_norm_sq_cliffordWaveletTransform {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (f : 𝓢(E, V)) :
    ∫ p, ‖cliffordWaveletTransform ψ f p.1 p.2‖ ^ 2 ∂cliffordWaveletMeasure m C = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_cliffordWaveletMeasure hC]
  simp_rw [smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_prod _ (integrable_inv_mul_norm_sq_cliffordWaveletTransform hm hψ f)]
  simp_rw [integral_const_mul]
  rw [integral_inv_mul_integral_norm_sq_cliffordWaveletTransform hm hψ f, ← mul_assoc,
    inv_mul_cancel₀ hC.ne', one_mul]

/-- `x ↦ u(x)† h(x)` is integrable for Schwartz `u`, `h`. -/
theorem integrable_cliffordPairingC_schwartz (u h : 𝓢(E, V)) :
    Integrable fun x => cliffordPairingC m (u x) (h x) :=
  ((u.integrable.norm.const_mul (2 ^ m)).mul_const (SchwartzMap.seminorm ℝ 0 0 h)).mono'
    (Continuous.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2) (f := fun x => (u x, h x))
      continuous_cliffordPairingC (u.continuous.prodMk h.continuous)).aestronglyMeasurable
    (Eventually.of_forall fun x => (norm_cliffordPairingC_le _ _).trans (by
      gcongr; exact SchwartzMap.norm_le_seminorm ℝ _ x))

/-- The transform of a Schwartz signal is additive in the signal. -/
theorem cliffordWaveletTransform_add (ψ f g : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform ψ (⇑(f + g)) a b =
      cliffordWaveletTransform ψ f a b + cliffordWaveletTransform ψ g a b := by
  have h1 := integrable_cliffordPairingC_schwartz (cliffordWaveletFamilySchwartz m ψ ha b) f
  have h2 := integrable_cliffordPairingC_schwartz (cliffordWaveletFamilySchwartz m ψ ha b) g
  simp only [cliffordWaveletFamilySchwartz_apply] at h1 h2
  rw [cliffordWaveletTransform, cliffordWaveletTransform, cliffordWaveletTransform, ← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [add_apply, map_add]

/-- Almost every point of the measure has `a > 0`. -/
theorem ae_pos_fst_cliffordWaveletMeasure (C : ℝ) : ∀ᵐ p ∂cliffordWaveletMeasure m C, 0 < p.1 := by
  rw [cliffordWaveletMeasure_eq]
  exact (withDensity_absolutelyContinuous _ _).ae_le ae_pos_fst

/-- **The transform of Schwartz signals** as a linear map into `L²((0, ∞) × ℝᵐ, C^{−1} a^{−(m+1)})`. -/
def cliffordWaveletSchwartzL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) : 𝓢(E, V) →ₗ[ℂ] Lp V 2 (cliffordWaveletMeasure m C) where
  toFun f := (memLp_cliffordWaveletTransform hm hC hψ f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ((ae_pos_fst_cliffordWaveletMeasure C).mono fun p hp => ?_)
    exact cliffordWaveletTransform_add ψ f g hp p.2
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun p => cliffordWaveletTransform_const_smul ψ f c p.1 p.2)

theorem cliffordWaveletSchwartzL2_coeFn {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (f : 𝓢(E, V)) :
    cliffordWaveletSchwartzL2 hm hC hψ f =ᵐ[cliffordWaveletMeasure m C]
      fun p => cliffordWaveletTransform ψ f p.1 p.2 :=
  (memLp_cliffordWaveletTransform hm hC hψ f).coeFn_toLp

/-- `‖T_ψ f‖ = ‖f‖` in `L²` for a Schwartz signal. -/
theorem norm_cliffordWaveletSchwartzL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (f : 𝓢(E, V)) :
    ‖cliffordWaveletSchwartzL2 hm hC hψ f‖ = ‖SchwartzMap.toLpCLM ℂ V 2 volume f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral_norm_sq, norm_sq_eq_integral_norm_sq,
    integral_congr_ae ((cliffordWaveletSchwartzL2_coeFn hm hC hψ f).mono fun p hp => by rw [hp]),
    integral_norm_sq_cliffordWaveletTransform hm hC hψ f, SchwartzMap.toLpCLM_apply]
  refine integral_congr_ae ((f.coeFn_toLp 2 volume).mono fun x hx => ?_)
  dsimp only
  rw [hx]

theorem denseRange_toLpCLM_complex :
    DenseRange (SchwartzMap.toLpCLM ℂ V 2 (volume : Measure E)) := by
  have h : DenseRange (SchwartzMap.toLpCLM ℝ V 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have he : ⇑(SchwartzMap.toLpCLM ℂ V 2 (volume : Measure E)) = ⇑(SchwartzMap.toLpCLM ℝ V 2 (volume : Measure E)) :=
    funext fun f => by simp
  rw [he]
  exact h

/-- **The continuous wavelet transform on `L²(ℝᵐ; ℂ_m)`**: the linear isometry
`L²(ℝᵐ; ℂ_m) → L²((0, ∞) × ℝᵐ, C^{−1} a^{−(m+1)})` extending the transform of Schwartz signals. -/
def cliffordWaveletL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C) (hψ : CliffordWaveletAdmissible ψ C) :
    Lp V 2 (volume : Measure E) →ₗᵢ[ℂ] Lp V 2 (cliffordWaveletMeasure m C) :=
  (cliffordWaveletSchwartzL2 hm hC hψ).extendOfIsometry (e := (SchwartzMap.toLpCLM ℂ V 2 volume).toLinearMap)
    denseRange_toLpCLM_complex (norm_cliffordWaveletSchwartzL2 hm hC hψ)

theorem cliffordWaveletL2_toLp {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (f : 𝓢(E, V)) :
    cliffordWaveletL2 hm hC hψ (f.toLp 2) = cliffordWaveletSchwartzL2 hm hC hψ f := by
  have h := LinearMap.extendOfNorm_eq (f := cliffordWaveletSchwartzL2 hm hC hψ)
    (e := (SchwartzMap.toLpCLM ℂ V 2 volume).toLinearMap) denseRange_toLpCLM_complex
    ⟨1, fun g => by rw [one_mul, norm_cliffordWaveletSchwartzL2]; rfl⟩ f
  rw [← h]
  rfl

/-! ## The transform in terms of `L²` inner products -/

/-- `⟨e, λ†μ⟩ = ⟨λe, μ⟩` in `ℂ_m`. -/
theorem inner_cliffordPairingC (e u v : V) :
    ⟪e, cliffordPairingC m u v⟫_ℂ = ⟪cliffordCoordMul u e, v⟫_ℂ := by
  rw [inner_eq_cliffordDagger_mul, inner_eq_cliffordDagger_mul, cliffordPairingC_apply, cliffordDagger_mul,
    cliffordCoordMul_assoc]

/-- The standard basis vector `e_B` of `ℂ_m`. -/
abbrev cliffordUnit (B : Finset (Fin m)) : V := EuclideanSpace.single B 1

/-- `λ = ∑_B ⟨e_B, λ⟩ e_B`. -/
theorem eq_sum_inner_cliffordUnit (x : V) : x = ∑ B, ⟪cliffordUnit B, x⟫_ℂ • cliffordUnit B := by
  ext A
  simp [EuclideanSpace.inner_single_left, Finset.sum_apply, Pi.single_apply]

/-- `λ†μ = ∑_B ⟨λ e_B, μ⟩ e_B`. -/
theorem cliffordPairingC_eq_sum_inner (u v : V) :
    cliffordPairingC m u v = ∑ B, ⟪cliffordCoordMul u (cliffordUnit B), v⟫_ℂ • cliffordUnit B := by
  conv_lhs => rw [eq_sum_inner_cliffordUnit (cliffordPairingC m u v)]
  simp only [inner_cliffordPairingC]

/-- `x ↦ u(x) e_B` for a Schwartz function `u`. -/
def schwartzMulUnit (u : 𝓢(E, V)) (B : Finset (Fin m)) : 𝓢(E, V) :=
  postcompCLM (cliffordMulRightCC (cliffordUnit B)) u

theorem schwartzMulUnit_apply (u : 𝓢(E, V)) (B : Finset (Fin m)) (x : E) :
    schwartzMulUnit u B x = cliffordCoordMul (u x) (cliffordUnit B) := rfl

/-- **The transform in terms of `L²` inner products**: for `f ∈ L²` and `a > 0`,
`T_ψ f(a, b) = ∑_B ⟨ψ^{a,b} e_B, f⟩ e_B`. -/
theorem cliffordWaveletTransform_eq_sum_inner (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (F : Lp V 2 (volume : Measure E)) :
    cliffordWaveletTransform ψ F a b =
      ∑ B, ⟪(schwartzMulUnit (cliffordWaveletFamilySchwartz m ψ ha b) B).toLp 2, F⟫_ℂ • cliffordUnit B := by
  set u := cliffordWaveletFamilySchwartz m ψ ha b
  have hpt : ∀ x, cliffordPairingC m (cliffordWaveletFamily ψ a b x) (F x) =
      ∑ B, ⟪schwartzMulUnit u B x, F x⟫_ℂ • cliffordUnit B := fun x => by
    rw [cliffordPairingC_eq_sum_inner]
    rfl
  have hint : ∀ B, Integrable fun x => ⟪schwartzMulUnit u B x, F x⟫_ℂ := fun B =>
    (L2.integrable_inner (𝕜 := ℂ) ((schwartzMulUnit u B).toLp 2 volume) F).congr
      (((schwartzMulUnit u B).coeFn_toLp 2 volume).mono fun x hx => by dsimp only; rw [hx])
  rw [cliffordWaveletTransform]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun B _ => (hint B).smul_const _]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [integral_smul_const, L2.inner_def]
  congr 1
  refine integral_congr_ae (((schwartzMulUnit u B).coeFn_toLp 2 volume).mono fun x hx => ?_)
  dsimp only
  rw [hx]

/-- The transform depends only on the class of the signal in `L²`. -/
theorem cliffordWaveletTransform_congr_ae (ψ : E → V) {f g : E → V} (h : f =ᵐ[volume] g) (a : ℝ) (b : E) :
    cliffordWaveletTransform ψ f a b = cliffordWaveletTransform ψ g a b :=
  integral_congr_ae (h.mono fun x hx => by dsimp only; rw [hx])

/-- For `a > 0`, `f ↦ T_ψ f(a, b)` is continuous on `L²`. -/
theorem continuous_cliffordWaveletTransform_L2 (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    Continuous fun F : Lp V 2 (volume : Measure E) => cliffordWaveletTransform ψ F a b := by
  simp_rw [cliffordWaveletTransform_eq_sum_inner ψ ha b]
  exact continuous_finsetSum _ fun B _ => by fun_prop

/-- **The isometry is given by the integral**: for every `f ∈ L²`,
`(cliffordWaveletL2 f)(a, b) = ∫ (ψ^{a,b})† f` for almost every `(a, b)`. -/
theorem cliffordWaveletL2_ae_eq {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (F : Lp V 2 (volume : Measure E)) :
    cliffordWaveletL2 hm hC hψ F =ᵐ[cliffordWaveletMeasure m C] fun p => cliffordWaveletTransform ψ F p.1 p.2 := by
  set T := cliffordWaveletL2 hm hC hψ
  have hF : F ∈ closure (Set.range fun g : 𝓢(E, V) => g.toLp 2 volume) := by
    have : DenseRange fun g : 𝓢(E, V) => g.toLp 2 volume := denseRange_toLpCLM_complex
    rw [this.closure_eq]
    exact Set.mem_univ F
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hF
  choose g hg using hy
  have hlimg : Tendsto (fun k => (g k).toLp 2 volume) atTop (𝓝 F) := by
    simp_rw [hg]; exact hlim
  have hT : Tendsto (fun k => cliffordWaveletSchwartzL2 hm hC hψ (g k)) atTop (𝓝 (T F)) := by
    simp_rw [← cliffordWaveletL2_toLp hm hC hψ]
    exact (T.continuous.tendsto F).comp hlimg
  have hmeas := tendstoInMeasure_of_tendsto_Lp hT
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂cliffordWaveletMeasure m C, ∀ k,
      cliffordWaveletSchwartzL2 hm hC hψ (g k) p = cliffordWaveletTransform ψ (g k) p.1 p.2 :=
    ae_all_iff.2 fun k => cliffordWaveletSchwartzL2_coeFn hm hC hψ (g k)
  filter_upwards [hae, hall, ae_pos_fst_cliffordWaveletMeasure C] with p hp hpk hp0
  refine tendsto_nhds_unique hp ?_
  simp_rw [hpk]
  have hc := ((continuous_cliffordWaveletTransform_L2 ψ hp0 p.2).tendsto F).comp
    (hlimg.comp hns.tendsto_atTop)
  refine hc.congr fun k => ?_
  simp only [Function.comp_apply]
  exact cliffordWaveletTransform_congr_ae ψ ((g (ns k)).coeFn_toLp 2 volume) p.1 p.2

/-! ## The `ℂ_m`-valued pairing of `L²` -/

/-- Right multiplication by `e_B` on `L²`. -/
def mulUnitLp {X : Type*} [MeasurableSpace X] {μ : Measure X} (B : Finset (Fin m)) (U : Lp V 2 μ) : Lp V 2 μ :=
  (cliffordMulRightCC (cliffordUnit B)).compLp U

/-- **`∫ U† W = ∑_B ⟨U e_B, W⟩ e_B`** for `U, W ∈ L²`; in particular `U† W` is integrable. -/
theorem integral_cliffordPairingC_eq_sum_inner {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (U W : Lp V 2 μ) :
    Integrable (fun x => cliffordPairingC m (U x) (W x)) μ ∧
      ∫ x, cliffordPairingC m (U x) (W x) ∂μ = ∑ B, ⟪mulUnitLp B U, W⟫_ℂ • cliffordUnit B := by
  have hpt : ∀ᵐ x ∂μ, cliffordPairingC m (U x) (W x) =
      ∑ B, ⟪(mulUnitLp B U : X → V) x, W x⟫_ℂ • cliffordUnit B := by
    have hall : ∀ᵐ x ∂μ, ∀ B : Finset (Fin m),
        (mulUnitLp B U : X → V) x = cliffordMulRightCC (cliffordUnit B) (U x) :=
      ae_all_iff.2 fun B => ContinuousLinearMap.coeFn_compLp _ _
    filter_upwards [hall] with x hx
    rw [cliffordPairingC_eq_sum_inner]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hx B]
    rfl
  have hint : Integrable (fun x => ∑ B, ⟪(mulUnitLp B U : X → V) x, W x⟫_ℂ • cliffordUnit B) μ :=
    integrable_finsetSum _ fun B _ => (L2.integrable_inner _ _).smul_const _
  refine ⟨hint.congr (hpt.mono fun x hx => hx.symm), ?_⟩
  rw [integral_congr_ae hpt, integral_finsetSum _ fun B _ => (L2.integrable_inner _ _).smul_const _]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [integral_smul_const, L2.inner_def]

/-- `T_ψ (g e_B) = (T_ψ g) e_B` for a Schwartz signal and `a > 0`. -/
theorem cliffordWaveletTransform_schwartzMulUnit (ψ g : 𝓢(E, V)) (B : Finset (Fin m)) {a : ℝ} (ha : 0 < a)
    (b : E) :
    cliffordWaveletTransform ψ (schwartzMulUnit g B) a b =
      cliffordMulRightCC (cliffordUnit B) (cliffordWaveletTransform ψ g a b) := by
  have hi := integrable_cliffordPairingC_schwartz (cliffordWaveletFamilySchwartz m ψ ha b) g
  simp only [cliffordWaveletFamilySchwartz_apply] at hi
  rw [cliffordWaveletTransform, cliffordWaveletTransform, ← (cliffordMulRightCC (cliffordUnit B)).integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [schwartzMulUnit_apply, cliffordPairingC_apply, cliffordPairingC_apply, ← cliffordCoordMul_assoc]
  rfl

/-- The isometry commutes with `U ↦ U e_B` on Schwartz signals. -/
theorem cliffordWaveletL2_mulUnit {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (g : 𝓢(E, V)) (B : Finset (Fin m)) :
    cliffordWaveletL2 hm hC hψ ((schwartzMulUnit g B).toLp 2) = mulUnitLp B (cliffordWaveletL2 hm hC hψ (g.toLp 2)) := by
  rw [cliffordWaveletL2_toLp, cliffordWaveletL2_toLp]
  refine Lp.ext ?_
  filter_upwards [cliffordWaveletSchwartzL2_coeFn hm hC hψ (schwartzMulUnit g B),
    ContinuousLinearMap.coeFn_compLp (cliffordMulRightCC (cliffordUnit B)) (cliffordWaveletSchwartzL2 hm hC hψ g),
    cliffordWaveletSchwartzL2_coeFn hm hC hψ g, ae_pos_fst_cliffordWaveletMeasure C] with p h1 h2 h3 hp
  rw [h1, mulUnitLp, h2, h3, cliffordWaveletTransform_schwartzMulUnit ψ g B hp]

/-- **The `ℂ_m`-valued Parseval formula on `L²`**: for a Schwartz `g` and `f ∈ L²`,
`∫ (T_ψ g)† T_ψ f d(C^{−1} a^{−(m+1)} da db) = ∫ g† f`. -/
theorem integral_cliffordPairingC_cliffordWaveletL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (g : 𝓢(E, V)) (F : Lp V 2 (volume : Measure E)) :
    ∫ p, cliffordPairingC m (cliffordWaveletL2 hm hC hψ (g.toLp 2) p) (cliffordWaveletL2 hm hC hψ F p)
        ∂cliffordWaveletMeasure m C =
      ∫ x, cliffordPairingC m (g x) (F x) := by
  rw [(integral_cliffordPairingC_eq_sum_inner _ _).2]
  have hg : ∫ x, cliffordPairingC m (g x) (F x) = ∫ x, cliffordPairingC m ((g.toLp 2 volume : E → V) x) (F x) :=
    integral_congr_ae ((g.coeFn_toLp 2 volume).mono fun x hx => by dsimp only; rw [hx])
  rw [hg, (integral_cliffordPairingC_eq_sum_inner _ _).2]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← cliffordWaveletL2_mulUnit, LinearIsometry.inner_map_map]
  congr 2

/-! ## The image of `L²` and the reproducing kernel -/

/-- **The image of `L²` is closed**: the transform is an isometry from a complete space. -/
theorem isClosed_range_cliffordWaveletL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) :
    IsClosed (Set.range (cliffordWaveletL2 hm hC hψ)) :=
  (cliffordWaveletL2 hm hC hψ).isometry.isUniformInducing.isComplete_range.isClosed

/-- `[K(a, b; ·, ·), F] = ∫ K(a, b; ã, b̃)† F(ã, b̃) dã/(C ã^{m+1}) db̃`, the right side of the
reproducing property. -/
def cliffordWaveletReproduce (ψ : E → V) (C : ℝ) (F : ℝ × E → V) (p : ℝ × E) : V :=
  ∫ q, cliffordPairingC m (cliffordWaveletKernelFunction ψ p.1 p.2 q.1 q.2) (F q) ∂cliffordWaveletMeasure m C

/-- The right side of the reproducing property in terms of inner products: for `a > 0`,
`[K(a, b; ·, ·), F] = ∑_B ⟨T_ψ(ψ^{a,b} e_B), F⟩ e_B`. -/
theorem cliffordWaveletReproduce_eq_sum_inner {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (F : Lp V 2 (cliffordWaveletMeasure m C)) {p : ℝ × E} (hp : 0 < p.1) :
    cliffordWaveletReproduce ψ C F p = ∑ B, ⟪cliffordWaveletL2 hm hC hψ
      ((schwartzMulUnit (cliffordWaveletFamilySchwartz m ψ hp p.2) B).toLp 2), F⟫_ℂ • cliffordUnit B := by
  set u := cliffordWaveletFamilySchwartz m ψ hp p.2
  have h1 : cliffordWaveletReproduce ψ C F p =
      ∫ q, cliffordPairingC m (cliffordWaveletL2 hm hC hψ (u.toLp 2) q) (F q) ∂cliffordWaveletMeasure m C := by
    rw [cliffordWaveletReproduce, cliffordWaveletL2_toLp]
    refine integral_congr_ae ((cliffordWaveletSchwartzL2_coeFn hm hC hψ u).mono fun q hq => ?_)
    dsimp only
    rw [hq]
    rfl
  rw [h1, (integral_cliffordPairingC_eq_sum_inner _ _).2]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [cliffordWaveletL2_mulUnit]

/-- **The reproducing property and its converse**: a function `F ∈ L²((0, ∞) × ℝᵐ, C^{−1} a^{−(m+1)})`
is the transform of a signal in `L²(ℝᵐ; ℂ_m)` if and only if
`F(a, b) = [K(a, b; ·, ·), F] = ∫ K(a, b; ã, b̃)† F(ã, b̃) dã/(C ã^{m+1}) db̃` for almost every `(a, b)`. -/
theorem cliffordWaveletL2_mem_range_iff {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (F : Lp V 2 (cliffordWaveletMeasure m C)) :
    F ∈ Set.range (cliffordWaveletL2 hm hC hψ) ↔
      F =ᵐ[cliffordWaveletMeasure m C] cliffordWaveletReproduce ψ C F := by
  set T := cliffordWaveletL2 hm hC hψ
  constructor
  · rintro ⟨f, rfl⟩
    filter_upwards [cliffordWaveletL2_ae_eq hm hC hψ f, ae_pos_fst_cliffordWaveletMeasure C] with p hf hp
    rw [hf, cliffordWaveletReproduce_eq_sum_inner hm hC hψ _ hp, cliffordWaveletTransform_eq_sum_inner ψ hp]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [LinearIsometry.inner_map_map]
  · intro hF
    set A : Lp V 2 (volume : Measure E) →L[ℂ] Lp V 2 (cliffordWaveletMeasure m C) := T.toContinuousLinearMap
    refine ⟨ContinuousLinearMap.adjoint A F, Lp.ext ?_⟩
    filter_upwards [cliffordWaveletL2_ae_eq hm hC hψ (ContinuousLinearMap.adjoint A F), hF,
      ae_pos_fst_cliffordWaveletMeasure C] with p h1 h2 hp
    rw [h1, h2, cliffordWaveletReproduce_eq_sum_inner hm hC hψ _ hp, cliffordWaveletTransform_eq_sum_inner ψ hp]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl

/-! ## The transform is not onto -/

/-- The transform of a Schwartz signal is continuous on `(0, ∞) × ℝᵐ`. -/
theorem continuousOn_cliffordWaveletTransform (ψ g : 𝓢(E, V)) :
    ContinuousOn (fun p : ℝ × E => cliffordWaveletTransform ψ g p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  refine hopen.continuousOn_iff.2 fun p hp => ?_
  have hp1 : 0 < p.1 := hp.1
  set M := SchwartzMap.seminorm ℝ 0 0 ψ
  refine continuousAt_of_dominated
    (bound := fun x => 2 ^ m * ((p.1 / 2) ^ (-(m : ℝ) / 2) * M) * ‖g x‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun q => Continuous.aestronglyMeasurable ?_
    unfold cliffordWaveletFamily
    have hc : Continuous fun x => ((q.1 ^ (-(m : ℝ) / 2)) • ψ (q.1⁻¹ • (x - q.2)), g x) := by fun_prop
    exact Continuous.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2)
      (f := fun x => ((q.1 ^ (-(m : ℝ) / 2)) • ψ (q.1⁻¹ • (x - q.2)), g x)) continuous_cliffordPairingC hc
  · have hev : ∀ᶠ q in 𝓝 p, p.1 / 2 < q.1 :=
      (continuous_fst.tendsto p).eventually (lt_mem_nhds (by linarith))
    filter_upwards [hev] with q hq
    refine Eventually.of_forall fun x => (norm_cliffordPairingC_le _ _).trans ?_
    have hq0 : 0 < q.1 := by linarith
    rw [cliffordWaveletFamily, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hq0 _)]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hq.le
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith : -(m : ℝ) / 2 ≤ 0)
    gcongr
    exact SchwartzMap.norm_le_seminorm ℝ _ _
  · exact g.integrable.norm.const_mul _
  · refine Eventually.of_forall fun x => ?_
    have h1 : ContinuousAt (fun q : ℝ × E => q.1 ^ (-(m : ℝ) / 2)) p :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hp1.ne')).comp continuous_fst.continuousAt
    have h2 : ContinuousAt (fun q : ℝ × E => q.1⁻¹) p :=
      (continuousAt_inv₀ hp1.ne').comp continuous_fst.continuousAt
    have h3 : ContinuousAt (fun q : ℝ × E => ψ (q.1⁻¹ • (x - q.2))) p :=
      ψ.continuous.continuousAt.comp (h2.smul (continuousAt_const.sub continuous_snd.continuousAt))
    exact ContinuousAt.comp (g := fun p : V × V => cliffordPairingC m p.1 p.2)
      (f := fun q : ℝ × E => (cliffordWaveletFamily ψ q.1 q.2 x, g x))
      continuous_cliffordPairingC.continuousAt ((h1.smul h3).prodMk continuousAt_const)

/-- `‖u‖² = ∫ |u|²` in `L²` for a Schwartz `u`. -/
theorem norm_sq_toLp_eq (u : 𝓢(E, V)) : ‖u.toLp 2 volume‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [norm_sq_eq_integral_norm_sq]
  exact integral_congr_ae ((u.coeFn_toLp 2 volume).mono fun x hx => by dsimp only; rw [hx])

/-- `‖ψ^{a,b}‖ = ‖ψ‖` in `L²`. -/
theorem norm_toLp_cliffordWaveletFamilySchwartz (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E) :
    ‖(cliffordWaveletFamilySchwartz m ψ ha b).toLp 2 volume‖ = ‖ψ.toLp 2 volume‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toLp_eq, norm_sq_toLp_eq]
  simp only [cliffordWaveletFamilySchwartz_apply, cliffordWaveletFamily, norm_smul, mul_pow, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ha _)]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖ψ (a⁻¹ • x)‖ ^ 2) b,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖ψ x‖ ^ 2) ha.le, finrank_euclideanSpace_fin, smul_eq_mul,
    ← mul_assoc, ← Real.rpow_natCast (a ^ (-(m : ℝ) / 2)) 2, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a m,
    ← Real.rpow_add ha]
  norm_num

/-- `‖u e_B‖ ≤ c ‖u‖` in `L²`. -/
theorem norm_toLp_schwartzMulUnit_le (u : 𝓢(E, V)) (B : Finset (Fin m)) :
    ‖(schwartzMulUnit u B).toLp 2 volume‖ ≤ ‖cliffordMulRightCC (cliffordUnit B)‖ * ‖u.toLp 2 volume‖ := by
  have h0 : 0 ≤ ‖cliffordMulRightCC (cliffordUnit B)‖ * ‖u.toLp 2 volume‖ := by positivity
  rw [← abs_of_nonneg (norm_nonneg ((schwartzMulUnit u B).toLp 2 volume)), ← abs_of_nonneg h0,
    ← sq_le_sq, mul_pow, norm_sq_toLp_eq, norm_sq_toLp_eq, ← integral_const_mul]
  refine integral_mono (((schwartzMulUnit u B).memLp 2).integrable_norm_pow two_ne_zero) ?_ fun x => ?_
  · exact ((u.memLp 2).integrable_norm_pow two_ne_zero).const_mul _
  · rw [schwartzMulUnit_apply, ← mul_pow]
    gcongr
    exact (cliffordMulRightCC (cliffordUnit B)).le_opNorm (u x)

/-- `‖T_ψ f(a, b)‖ ≤ K ‖f‖` for `f ∈ L²` and `a > 0`, with `K` independent of `(a, b)`. -/
theorem norm_cliffordWaveletTransform_le (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (F : Lp V 2 (volume : Measure E)) :
    ‖cliffordWaveletTransform ψ F a b‖ ≤
      (∑ B, ‖cliffordMulRightCC (cliffordUnit (m := m) B)‖) * ‖ψ.toLp 2 volume‖ * ‖F‖ := by
  rw [cliffordWaveletTransform_eq_sum_inner ψ ha b, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  rw [← norm_toLp_cliffordWaveletFamilySchwartz ψ ha b]
  exact norm_toLp_schwartzMulUnit_le _ B

theorem cliffordWaveletTransform_sub_L2 (ψ : 𝓢(E, V)) {a : ℝ} (ha : 0 < a) (b : E)
    (F G : Lp V 2 (volume : Measure E)) :
    cliffordWaveletTransform ψ F a b - cliffordWaveletTransform ψ G a b =
      cliffordWaveletTransform ψ (⇑(F - G)) a b := by
  rw [cliffordWaveletTransform_eq_sum_inner ψ ha, cliffordWaveletTransform_eq_sum_inner ψ ha,
    cliffordWaveletTransform_eq_sum_inner ψ ha, ← Finset.sum_sub_distrib]
  simp only [inner_sub_right, sub_smul]

/-- The transform of a signal in `L²` is continuous on `(0, ∞) × ℝᵐ`, as a uniform limit of
transforms of Schwartz signals. -/
theorem continuousOn_cliffordWaveletTransform_L2 (ψ : 𝓢(E, V)) (F : Lp V 2 (volume : Measure E)) :
    ContinuousOn (fun p : ℝ × E => cliffordWaveletTransform ψ F p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hF : F ∈ closure (Set.range fun g : 𝓢(E, V) => g.toLp 2 volume) := by
    have : DenseRange fun g : 𝓢(E, V) => g.toLp 2 volume := denseRange_toLpCLM_complex
    rw [this.closure_eq]
    exact Set.mem_univ F
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hF
  choose g hg using hy
  have hlimg : Tendsto (fun k => (g k).toLp 2 volume) atTop (𝓝 F) := by
    simp_rw [hg]; exact hlim
  obtain ⟨K, hKdef⟩ : ∃ K, K = (∑ B, ‖cliffordMulRightCC (cliffordUnit (m := m) B)‖) * ‖ψ.toLp 2 volume‖ :=
    ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  have hcont : ∀ k, ContinuousOn (fun p : ℝ × E => cliffordWaveletTransform ψ (g k) p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.univ) := fun k => continuousOn_cliffordWaveletTransform ψ (g k)
  have hU : TendstoUniformlyOn (fun k (p : ℝ × E) => cliffordWaveletTransform ψ (g k) p.1 p.2)
      (fun p : ℝ × E => cliffordWaveletTransform ψ F p.1 p.2) atTop (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hd := (tendsto_iff_dist_tendsto_zero.1 hlimg)
    have hev : ∀ᶠ k in atTop, dist ((g k).toLp 2 volume) F < ε / (K + 1) :=
      hd.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev] with k hk p hp
    have hp0 : 0 < p.1 := hp.1
    have h1 : dist (cliffordWaveletTransform ψ F p.1 p.2) (cliffordWaveletTransform ψ (g k) p.1 p.2) ≤
        K * dist ((g k).toLp 2 volume) F := by
      rw [dist_eq_norm, cliffordWaveletTransform_congr_ae ψ ((g k).coeFn_toLp 2 volume).symm,
        cliffordWaveletTransform_sub_L2 ψ hp0, hKdef, dist_comm, dist_eq_norm]
      exact norm_cliffordWaveletTransform_le ψ hp0 p.2 _
    refine h1.trans_lt ?_
    calc K * dist ((g k).toLp 2 volume) F ≤ K * (ε / (K + 1)) := by gcongr
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  exact hU.continuousOn (Frequently.of_forall hcont)

/-- The measure of `[1, 2] × B̄(0, 1)` is finite. -/
theorem cliffordWaveletMeasure_Icc_prod_closedBall_lt_top (C : ℝ) :
    cliffordWaveletMeasure m C (Set.Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : E) 1) < ∞ := by
  rw [cliffordWaveletMeasure, Measure.prod_prod]
  refine ENNReal.mul_lt_top ?_ measure_closedBall_lt_top
  rw [withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  calc ∫⁻ a in Set.Icc (1 : ℝ) 2 ∩ Set.Ioi 0, (cliffordWaveletDensity m C a : ℝ≥0∞)
      ≤ ∫⁻ a in Set.Icc (1 : ℝ) 2, ((Real.toNNReal |C⁻¹|) : ℝ≥0∞) := by
        refine (lintegral_mono_set Set.inter_subset_left).trans (setLIntegral_mono measurable_const fun a ha => ?_)
        have ha1 : 1 ≤ a := ha.1
        have h1 : (a ^ (m + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ha1)
        have h0 : 0 ≤ (a ^ (m + 1))⁻¹ := by positivity
        rw [ENNReal.coe_le_coe, cliffordWaveletDensity]
        refine Real.toNNReal_le_toNNReal ?_
        calc C⁻¹ * (a ^ (m + 1))⁻¹ ≤ |C⁻¹| * (a ^ (m + 1))⁻¹ := by gcongr; exact le_abs_self _
          _ ≤ |C⁻¹| * 1 := by gcongr
          _ = _ := mul_one _
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- **The transform of a signal of `L²` is not the indicator of `[1, 2] × B̄(0, 1)`** (times `e_∅`),
almost everywhere for `C^{−1} a^{−(m+1)} da db`, `C > 0`, for any Schwartz `ψ`: the transform is continuous. -/
theorem not_ae_eq_indicator_cliffordWaveletTransform (ψ : 𝓢(E, V)) {C : ℝ} (hC : 0 < C)
    (f : Lp V 2 (volume : Measure E)) :
    ¬ (fun p : ℝ × E => cliffordWaveletTransform ψ f p.1 p.2) =ᵐ[cliffordWaveletMeasure m C]
      (Set.Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : E) 1).indicator fun _ => cliffordUnit ∅ := by
  intro hae0
  set S : Set (ℝ × E) := Set.Icc (1 : ℝ) 2 ×ˢ Metric.closedBall 0 1
  set ν : Measure (ℝ × E) := (volume.restrict (Set.Ioi 0)).prod volume
  have hν : ν = (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  set e : V := cliffordUnit ∅
  have hae : (fun p : ℝ × E => cliffordWaveletTransform ψ f p.1 p.2) =ᵐ[ν] S.indicator fun _ => e := by
    rw [cliffordWaveletMeasure_eq, EventuallyEq, ae_withDensity_iff
      (f := fun p : ℝ × E => (cliffordWaveletDensity m C p.1 : ℝ≥0∞))
      ((measurable_cliffordWaveletDensity C).comp measurable_fst).coe_nnreal_ennreal] at hae0
    filter_upwards [hae0, ae_pos_fst] with p h1 hp
    refine h1 ?_
    rw [ne_eq, ENNReal.coe_eq_zero, cliffordWaveletDensity, Real.toNNReal_eq_zero, not_le]
    positivity
  have hcont := continuousOn_cliffordWaveletTransform_L2 ψ f
  set T := fun p : ℝ × E => cliffordWaveletTransform ψ f p.1 p.2
  set U1 : Set (ℝ × E) := Set.Ioo 1 2 ×ˢ Metric.ball 0 1
  set U0 : Set (ℝ × E) := Set.Ioi 2 ×ˢ Set.univ
  have hU1o : IsOpen U1 := isOpen_Ioo.prod Metric.isOpen_ball
  have hU0o : IsOpen U0 := isOpen_Ioi.prod isOpen_univ
  have hU1 : U1 ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp => by
    have : 1 < p.1 := hp.1.1
    exact ⟨show (0 : ℝ) < p.1 by linarith, Set.mem_univ _⟩
  have hU0 : U0 ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp => by
    have : 2 < p.1 := hp.1
    exact ⟨show (0 : ℝ) < p.1 by linarith, Set.mem_univ _⟩
  have hres : ∀ U, U ⊆ Set.Ioi 0 ×ˢ Set.univ → (volume.prod volume).restrict U ≤ ν :=
    fun U hsub => by
      rw [hν]
      exact Measure.restrict_mono hsub le_rfl
  have h1 : Set.EqOn T (fun _ => e) U1 := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume.prod volume) ?_ hU1o (hcont.mono hU1) continuousOn_const
    have h := ae_mono (hres U1 hU1) hae
    filter_upwards [h, ae_restrict_mem hU1o.measurableSet] with p hp hpU
    rw [hp, Set.indicator_of_mem (Set.prod_mono Set.Ioo_subset_Icc_self Metric.ball_subset_closedBall hpU)]
  have h0 : Set.EqOn T (fun _ => (0 : V)) U0 := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume.prod volume) ?_ hU0o (hcont.mono hU0) continuousOn_const
    have h := ae_mono (hres U0 hU0) hae
    filter_upwards [h, ae_restrict_mem hU0o.measurableSet] with p hp hpU
    rw [hp, Set.indicator_of_notMem]
    intro hpS
    have := hpS.1.2
    have := hpU.1
    simp only [Set.mem_Ioi] at this
    linarith
  set p0 : ℝ × E := (2, 0)
  have hp0 : p0 ∈ Set.Ioi 0 ×ˢ Set.univ := ⟨by norm_num [p0], Set.mem_univ _⟩
  have hca : ContinuousAt T p0 := hcont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp0)
  have hcl1 : p0 ∈ closure U1 := by
    rw [closure_prod_eq, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    exact ⟨⟨by norm_num, le_rfl⟩, subset_closure (Metric.mem_ball_self one_pos)⟩
  have hcl0 : p0 ∈ closure U0 := by
    rw [closure_prod_eq, closure_Ioi, closure_univ]
    exact ⟨le_rfl, Set.mem_univ _⟩
  have e1 : T p0 ∈ closure (T '' U1) := hca.continuousWithinAt.mem_closure_image hcl1
  have e0 : T p0 ∈ closure (T '' U0) := hca.continuousWithinAt.mem_closure_image hcl0
  have s1 : T '' U1 ⊆ {e} := by rintro _ ⟨p, hp, rfl⟩; exact h1 hp
  have s0 : T '' U0 ⊆ {0} := by rintro _ ⟨p, hp, rfl⟩; exact h0 hp
  have e1' := closure_mono s1 e1
  have e0' := closure_mono s0 e0
  rw [closure_singleton] at e1' e0'
  have he : e ≠ 0 := by
    intro h
    have := congrArg (fun v : V => v ∅) h
    simp [e] at this
  exact he (e1'.symm.trans e0')

/-- **The transform is not onto** `L²((0, ∞) × ℝᵐ, C^{−1} a^{−(m+1)})`: the indicator of
`[1, 2] × B̄(0, 1)` is not the transform of any signal in `L²(ℝᵐ; ℂ_m)`. -/
theorem exists_not_mem_range_cliffordWaveletL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) :
    ∃ G : Lp V 2 (cliffordWaveletMeasure m C), G ∉ Set.range (cliffordWaveletL2 hm hC hψ) := by
  have hSm : MeasurableSet (Set.Icc (1 : ℝ) 2 ×ˢ Metric.closedBall (0 : E) 1) :=
    measurableSet_Icc.prod measurableSet_closedBall
  refine ⟨indicatorConstLp 2 hSm (cliffordWaveletMeasure_Icc_prod_closedBall_lt_top C).ne
    (cliffordUnit ∅), ?_⟩
  rintro ⟨f, hf⟩
  refine not_ae_eq_indicator_cliffordWaveletTransform ψ hC f ?_
  filter_upwards [cliffordWaveletL2_ae_eq hm hC hψ f, indicatorConstLp_coeFn (p := 2) (hs := hSm)
    (hμs := (cliffordWaveletMeasure_Icc_prod_closedBall_lt_top C).ne) (c := cliffordUnit ∅)] with p h1 h2
  rw [← h1, hf, h2]

/-- **The image is a right `ℂ_m`-module**: `T_ψ (f e_B) = (T_ψ f) e_B` for every `f ∈ L²`, so the
image is invariant under right multiplication by the `e_B`, hence by `ℂ_m`. -/
theorem cliffordWaveletL2_mulUnitLp {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (B : Finset (Fin m)) (F : Lp V 2 (volume : Measure E)) :
    cliffordWaveletL2 hm hC hψ (mulUnitLp B F) = mulUnitLp B (cliffordWaveletL2 hm hC hψ F) := by
  have hd : DenseRange fun g : 𝓢(E, V) => g.toLp 2 volume := denseRange_toLpCLM_complex
  have hc : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X}, Continuous (mulUnitLp (m := m) (μ := μ) B) :=
    fun {X} _ {μ} => ((cliffordMulRightCC (cliffordUnit B)).compLpL 2 μ).continuous
  refine hd.induction_on F (isClosed_eq ((cliffordWaveletL2 hm hC hψ).continuous.comp hc)
    (hc.comp (cliffordWaveletL2 hm hC hψ).continuous)) fun g => ?_
  rw [← cliffordWaveletL2_mulUnit]
  rfl

theorem mulUnitLp_mem_range_cliffordWaveletL2 {ψ : 𝓢(E, V)} {C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hψ : CliffordWaveletAdmissible ψ C) (B : Finset (Fin m)) {F : Lp V 2 (cliffordWaveletMeasure m C)}
    (hF : F ∈ Set.range (cliffordWaveletL2 hm hC hψ)) :
    mulUnitLp B F ∈ Set.range (cliffordWaveletL2 hm hC hψ) := by
  obtain ⟨f, rfl⟩ := hF
  exact ⟨mulUnitLp B f, cliffordWaveletL2_mulUnitLp hm hC hψ B f⟩

end CliffordAnalysis
