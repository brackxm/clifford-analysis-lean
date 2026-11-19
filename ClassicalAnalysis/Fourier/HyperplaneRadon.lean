/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Fourier.Convolution

/-!
# The Radon transform on hyperplanes

For a unit vector `n` of a finite-dimensional real inner product space `V` and `s ∈ ℝ`, the Radon
transform integrates `f` over the hyperplane `⟨x, n⟩ = s`:

  `R[f](n, s) = ∫_{n^⊥} f(sn + y) dy`,

the integral over the orthogonal complement `(ℝ ∙ n)ᗮ` with its Lebesgue measure.  The map
`(s, y) ↦ sn + y` is a linear isometry `ℝ × n^⊥ ≃ V` (`radonFrame`), hence measure preserving, and
Fubini gives `∫ R[f](n, s) ds = ∫ f`.

* `radonTransform` — the transform, for functions valued in any real normed space;
* `measurePreserving_radonFrame`, `integrable_radonTransform`, `integral_radonTransform` — Fubini;
* `radonTransform_neg` — `R[f](−n, −s) = R[f](n, s)`;
* `radonTransform_comp_add` — **translation**: `R[f(· + t)](n, s) = R[f](n, s + ⟨t, n⟩)`;
* `fourier_radonTransform` — **the central slice theorem**: `F_{s→q}[R[f](n, s)](q) = F[f](qn)` for
  integrable `f`; `integral_radonTransform_mul` — `∫ R[f](n, s)ψ(s) ds = ∫ f(x)ψ(⟨x, n⟩) dx`;
* `radonSchwartz`, `radonSchwartz_apply` — on Schwartz functions `R[f](n, ·) = F⁻¹[q ↦ F[f](qn)]`, a
  continuous linear map `𝓢(V) → 𝓢(ℝ)`, with `radonTransform_sum`;
* `radonTransform_lineDerivOp`, `radonTransform_lineDerivOp_single` — **the derivative rule**
  `R[∂_v f](n, s) = ⟨v, n⟩ ∂_s R[f](n, s)`; `radonTransform_convolution` — **the convolution rule**
  `R[f₁ ∗ f₂](n, ·) = R[f₁](n, ·) ∗ R[f₂](n, ·)`, for Schwartz functions ([BDKD07, Lemma 5.2]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Module
open scoped FourierTransform InnerProductSpace SchwartzMap Convolution

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The hyperplane frame -/

variable (n : V)

/-- `(s, y) ↦ sn + y`, `ℝ × n^⊥ → V`, on the `L²` product. -/
def radonFrameLinear : WithLp 2 (ℝ × (ℝ ∙ n)ᗮ) →ₗ[ℝ] V :=
  ((LinearMap.fst ℝ ℝ (ℝ ∙ n)ᗮ).smulRight n + (ℝ ∙ n)ᗮ.subtype ∘ₗ LinearMap.snd ℝ ℝ (ℝ ∙ n)ᗮ) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ n)ᗮ)).toLinearMap

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem radonFrameLinear_apply (p : WithLp 2 (ℝ × (ℝ ∙ n)ᗮ)) :
    radonFrameLinear n p = p.fst • n + (p.snd : V) := rfl

variable {n}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `‖sn + y‖² = s² + ‖y‖²` for `y ⊥ n`, `‖n‖ = 1`. -/
theorem norm_smul_add_sq (hn : ‖n‖ = 1) (s : ℝ) (y : (ℝ ∙ n)ᗮ) :
    ‖s • n + (y : V)‖ ^ 2 = s ^ 2 + ‖y‖ ^ 2 := by
  have h0 : ⟪s • n, (y : V)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2, mul_zero]
  rw [norm_add_sq_real, h0, mul_zero, add_zero, norm_smul, mul_pow, hn, one_pow, mul_one,
    Real.norm_eq_abs, sq_abs, Submodule.norm_coe]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `x = ⟨x, n⟩n + (x − ⟨x, n⟩n)` with the second term in `n^⊥`, for `‖n‖ = 1`. -/
theorem sub_inner_smul_mem (hn : ‖n‖ = 1) (x : V) : x - ⟪x, n⟫_ℝ • n ∈ (ℝ ∙ n)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, real_inner_comm, sub_self]

/-- **The hyperplane frame** `ℝ × n^⊥ ≃ V`, `(s, y) ↦ sn + y`, a linear isometry of the `L²`
product for `‖n‖ = 1`. -/
def radonFrame (hn : ‖n‖ = 1) : WithLp 2 (ℝ × (ℝ ∙ n)ᗮ) ≃ₗᵢ[ℝ] V :=
  LinearIsometryEquiv.ofSurjective
    ⟨radonFrameLinear n, fun p => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), radonFrameLinear_apply,
        norm_smul_add_sq hn, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]⟩
    fun x => ⟨WithLp.toLp 2 (⟪x, n⟫_ℝ, ⟨_, sub_inner_smul_mem hn x⟩), by
      change radonFrameLinear n _ = x
      rw [radonFrameLinear_apply]
      exact add_sub_cancel _ x⟩

/-- **`(s, y) ↦ sn + y` is measure preserving** `ℝ × n^⊥ → V`, `‖n‖ = 1`. -/
theorem measurePreserving_radonFrame (hn : ‖n‖ = 1) :
    MeasurePreserving (fun p : ℝ × (ℝ ∙ n)ᗮ => p.1 • n + (p.2 : V)) :=
  (radonFrame hn).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (ℝ ∙ n)ᗮ)

theorem measurableEmbedding_radonFrame (hn : ‖n‖ = 1) :
    MeasurableEmbedding (fun p : ℝ × (ℝ ∙ n)ᗮ => p.1 • n + (p.2 : V)) :=
  (radonFrame hn).toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (ℝ × (ℝ ∙ n)ᗮ)).measurableEmbedding

/-! ## The transform -/

variable (n) in
/-- **The Radon transform** `R[f](n, s) = ∫_{⟨x, n⟩ = s} f = ∫_{n^⊥} f(sn + y) dy`. -/
def radonTransform (f : V → F) (s : ℝ) : F :=
  ∫ y : (ℝ ∙ n)ᗮ, f (s • n + y)

omit [NormedSpace ℝ F] in
/-- **Fubini**: for integrable `f`, almost every hyperplane section is integrable. -/
theorem ae_integrable_radonTransform_slice (hn : ‖n‖ = 1) {f : V → F} (hf : Integrable f) :
    ∀ᵐ s : ℝ, Integrable fun y : (ℝ ∙ n)ᗮ => f (s • n + y) :=
  ((measurePreserving_radonFrame hn).integrable_comp_emb
    (measurableEmbedding_radonFrame hn) |>.2 hf).prod_right_ae

/-- **The Radon transform of an integrable function is integrable.** -/
theorem integrable_radonTransform (hn : ‖n‖ = 1) {f : V → F} (hf : Integrable f) :
    Integrable (radonTransform n f) :=
  ((measurePreserving_radonFrame hn).integrable_comp_emb
    (measurableEmbedding_radonFrame hn) |>.2 hf).integral_prod_left

/-- **Fubini**: `∫ R[f](n, s) ds = ∫ f`. -/
theorem integral_radonTransform (hn : ‖n‖ = 1) {f : V → F} (hf : Integrable f) :
    ∫ s, radonTransform n f s = ∫ x, f x := by
  have h := (measurePreserving_radonFrame hn).integrable_comp_emb
    (measurableEmbedding_radonFrame hn) |>.2 hf
  rw [← (measurePreserving_radonFrame hn).integral_comp
    (measurableEmbedding_radonFrame hn)]
  exact (integral_prod _ h).symm

/-- **`R[f](−n, −s) = R[f](n, s)`**: the hyperplanes `⟨x, −n⟩ = −s` and `⟨x, n⟩ = s` agree. -/
theorem radonTransform_neg (f : V → F) (s : ℝ) :
    radonTransform (-n) f (-s) = radonTransform n f s := by
  have h : (ℝ ∙ (-n))ᗮ = (ℝ ∙ n)ᗮ := by rw [← Set.neg_singleton, Submodule.span_neg]
  simp only [radonTransform, neg_smul_neg]
  exact (LinearIsometryEquiv.ofEq _ _ h).measurePreserving.integral_comp
    (LinearIsometryEquiv.ofEq _ _ h).toHomeomorph.measurableEmbedding
    (fun y : (ℝ ∙ n)ᗮ => f (s • n + (y : V)))

/-- **Translation** [BDKD07, Lemma 5.2 (i)]: `R[f(· + t)](n, s) = R[f](n, s + ⟨t, n⟩)`. -/
theorem radonTransform_comp_add (hn : ‖n‖ = 1) (f : V → F) (t : V) (s : ℝ) :
    radonTransform n (fun x => f (x + t)) s = radonTransform n f (s + ⟪t, n⟫_ℝ) := by
  set w : (ℝ ∙ n)ᗮ := ⟨_, sub_inner_smul_mem hn t⟩
  have e : ∀ y : (ℝ ∙ n)ᗮ, s • n + (y : V) + t = (s + ⟪t, n⟫_ℝ) • n + ((y + w : (ℝ ∙ n)ᗮ) : V) :=
    fun y => by simp only [w, Submodule.coe_add, add_smul]; abel
  simp only [radonTransform, e]
  exact integral_add_right_eq_self (fun y : (ℝ ∙ n)ᗮ => f ((s + ⟪t, n⟫_ℝ) • n + (y : V))) w

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem inner_smul_add_smul (hn : ‖n‖ = 1) (s q : ℝ) (y : (ℝ ∙ n)ᗮ) :
    ⟪s • n + (y : V), q • n⟫_ℝ = s * q := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2]
  ring

/-- **The central slice theorem** [BDKD07, Lemma 5.1, (5.2)]: for integrable `f`,
`F_{s→q}[R[f](n, s)](q) = F[f](qn)`. -/
theorem fourier_radonTransform {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hn : ‖n‖ = 1) {f : V → F} (hf : Integrable f) (q : ℝ) :
    𝓕 (radonTransform n f) q = 𝓕 f (q • n) := by
  have hmp := measurePreserving_radonFrame hn
  have he := measurableEmbedding_radonFrame hn
  have hg : Integrable fun x : V => 𝐞 (-⟪x, q • n⟫_ℝ) • f x :=
    (Real.fourierIntegral_convergent_iff (q • n)).2 hf
  rw [Real.fourier_real_eq, Real.fourier_eq, ← hmp.integral_comp he]
  refine Eq.trans ?_ (integral_prod _ ((hmp.integrable_comp_emb he).2 hg)).symm
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [radonTransform, Function.comp_apply, inner_smul_add_smul hn, Circle.smul_def]
  rw [integral_smul]

/-- **`R` is the pushforward of `f dx` under `x ↦ ⟨x, n⟩`**: `∫ R[f](n, s)ψ(s) ds = ∫ f(x)ψ(⟨x, n⟩) dx`
for integrable `f` and bounded continuous `ψ`. -/
theorem integral_radonTransform_mul (hn : ‖n‖ = 1) {f : V → ℝ} (hf : Integrable f) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {c : ℝ} (hc : ∀ t, ‖ψ t‖ ≤ c) :
    ∫ s, radonTransform n f s * ψ s = ∫ x, f x * ψ ⟪x, n⟫_ℝ := by
  have hint : Integrable fun x => f x * ψ ⟪x, n⟫_ℝ :=
    hf.mul_bdd (hψ.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hc _)
  rw [← integral_radonTransform hn hint]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [radonTransform]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h := inner_smul_add_smul hn s 1 y
  rw [one_smul, mul_one] at h
  simp only [h]

/-! ## Schwartz functions -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem antilipschitzWith_smul_right (hn : ‖n‖ = 1) : AntilipschitzWith 1 fun q : ℝ => q • n :=
  AntilipschitzWith.of_le_mul_dist fun q q' => by
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, hn, mul_one, NNReal.coe_one, one_mul]

omit [MeasurableSpace V] [BorelSpace V] in
/-- `dim n^⊥ = dim V − 1`. -/
theorem finrank_orthogonal_add_one (hn : ‖n‖ = 1) :
    finrank ℝ (ℝ ∙ n)ᗮ + 1 = finrank ℝ V := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
  rw [finrank_span_singleton (norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero))] at h
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [CompleteSpace E] in
/-- A Schwartz function is dominated on the hyperplanes `⟨x, n⟩ = s` by `C(1 + |y|)^{−dim V}`,
uniformly in `s`, which is integrable on `n^⊥`. -/
theorem exists_norm_le_radon_bound (hn : ‖n‖ = 1) (f : 𝓢(V, E)) :
    ∃ C, ∀ (s : ℝ) (y : (ℝ ∙ n)ᗮ),
      ‖f (s • n + y)‖ ≤ C * (1 + ‖y‖) ^ (-(finrank ℝ V : ℝ)) := by
  set k := finrank ℝ V
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f,
    fun s y => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl f
    (s • n + y)
  rw [norm_iteratedFDeriv_zero] at h
  have hy : ‖(y : V)‖ ≤ ‖s • n + y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_smul_add_sq hn, Submodule.norm_coe]
    nlinarith [sq_nonneg s]
  have hpos : 0 < (1 + ‖y‖) ^ (k : ℝ) := by positivity
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast,
    mul_comm]
  refine le_trans ?_ h
  gcongr
  exact (Submodule.norm_coe y) ▸ hy

theorem integrable_radon_bound (hn : ‖n‖ = 1) :
    Integrable fun y : (ℝ ∙ n)ᗮ => (1 + ‖y‖) ^ (-(finrank ℝ V : ℝ)) :=
  integrable_one_add_norm (by have := finrank_orthogonal_add_one hn; norm_cast; omega)

omit [CompleteSpace E] in
/-- **The Radon transform of a Schwartz function is continuous** in `s`. -/
theorem continuous_radonTransform (hn : ‖n‖ = 1) (f : 𝓢(V, E)) :
    Continuous (radonTransform n f) := by
  obtain ⟨C, hC⟩ := exists_norm_le_radon_bound hn f
  exact continuous_of_dominated (fun s => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (fun s => Eventually.of_forall (hC s)) ((integrable_radon_bound hn).const_mul C)
    (Eventually.of_forall fun y => f.continuous.comp (by fun_prop))

variable (n) in
/-- **The Radon transform on Schwartz functions**, `𝓢(V) → 𝓢(ℝ)`, through the central slice
theorem: `R[f](n, ·) = F⁻¹[q ↦ F[f](qn)]` (`radonSchwartz_apply`). -/
def radonSchwartz (hn : ‖n‖ = 1) : 𝓢(V, E) →L[ℂ] 𝓢(ℝ, E) :=
  (FourierTransform.fourierInvCLM ℂ 𝓢(ℝ, E)).comp
    ((SchwartzMap.compCLMOfAntilipschitz ℂ
        ((ContinuousLinearMap.toSpanSingleton ℝ n).hasTemperateGrowth)
        (antilipschitzWith_smul_right hn)).comp (FourierTransform.fourierCLM ℂ 𝓢(V, E)))

/-- `F[R[f](n, ·)](q) = F[f](qn)` on Schwartz functions. -/
theorem fourier_radonSchwartz (hn : ‖n‖ = 1) (f : 𝓢(V, E)) (q : ℝ) :
    𝓕 (radonSchwartz n hn f) q = 𝓕 f (q • n) := by
  simp [radonSchwartz]
  rfl

/-- **`radonSchwartz` is the Radon transform**: `R[f](n, s) = ∫_{n^⊥} f(sn + y) dy`. -/
theorem radonSchwartz_apply (hn : ‖n‖ = 1) (f : 𝓢(V, E)) (s : ℝ) :
    radonSchwartz n hn f s = radonTransform n f s := by
  have hF : 𝓕 (radonTransform n f) = ⇑(𝓕 (radonSchwartz n hn f) : 𝓢(ℝ, E)) := funext fun q => by
    rw [fourier_radonTransform hn f.integrable, fourier_radonSchwartz, SchwartzMap.fourier_coe]
  have h := (continuous_radonTransform hn f).fourierInv_fourier_eq
    (integrable_radonTransform hn f.integrable)
    (by rw [hF]; exact (𝓕 (radonSchwartz n hn f) : 𝓢(ℝ, E)).integrable)
  rw [hF, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq] at h
  exact congrFun h s

theorem coe_radonSchwartz (hn : ‖n‖ = 1) (f : 𝓢(V, E)) :
    ⇑(radonSchwartz n hn f) = radonTransform n f :=
  funext (radonSchwartz_apply hn f)

/-- **Linearity** on Schwartz functions: `R[∑ᵢ gᵢ](n, s) = ∑ᵢ R[gᵢ](n, s)`. -/
theorem radonTransform_sum (hn : ‖n‖ = 1) {ι : Type*} (t : Finset ι) (g : ι → 𝓢(V, E)) (s : ℝ) :
    radonTransform n (fun x => ∑ i ∈ t, g i x) s = ∑ i ∈ t, radonTransform n (g i) s := by
  have e : (fun x => ∑ i ∈ t, g i x) = ⇑(∑ i ∈ t, g i) := funext fun x => by
    rw [sum_apply]
  rw [e, ← radonSchwartz_apply hn, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ => radonSchwartz_apply hn _ s

/-- Two Schwartz functions on `ℝ` with the same Fourier transform agree. -/
theorem schwartz_eq_of_fourier_apply_eq {g h : 𝓢(ℝ, E)} (hgh : ∀ q, 𝓕 g q = 𝓕 h q) : g = h :=
  (FourierTransform.fourierCLE ℂ 𝓢(ℝ, E)).injective (SchwartzMap.ext hgh)

open LineDeriv in
/-- **The derivative rule** [BDKD07, Lemma 5.2 (ii)] on Schwartz functions:
`R[∂_v f](n, ·) = ⟨v, n⟩ ∂_s R[f](n, ·)`. -/
theorem radonSchwartz_lineDerivOp (hn : ‖n‖ = 1) (f : 𝓢(V, E)) (v : V) :
    radonSchwartz n hn (∂_{v} f) = ⟪v, n⟫_ℝ • ∂_{(1 : ℝ)} (radonSchwartz n hn f) := by
  have h1 : (inner ℝ · v : V → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have h2 : (inner ℝ · (1 : ℝ) : ℝ → ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
  refine schwartz_eq_of_fourier_apply_eq fun q => ?_
  rw [fourier_radonSchwartz, SchwartzMap.fourier_lineDerivOp_eq, FourierTransform.fourier_smul,
    SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply h1,
    SchwartzMap.smulLeftCLM_apply_apply h2, fourier_radonSchwartz, real_inner_smul_left,
    ← Complex.coe_smul, smul_smul]
  congr 1
  simp only [real_inner_comm v n, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

open LineDeriv in
/-- **The derivative rule** [BDKD07, Lemma 5.2 (ii)]: `R[∂_v f](n, s) = ⟨v, n⟩ ∂_s R[f](n, s)` for
Schwartz `f`. -/
theorem radonTransform_lineDerivOp (hn : ‖n‖ = 1) (f : 𝓢(V, E)) (v : V) (s : ℝ) :
    radonTransform n ⇑(∂_{v} f : 𝓢(V, E)) s = ⟪v, n⟫_ℝ • deriv (radonTransform n f) s := by
  rw [← radonSchwartz_apply hn, radonSchwartz_lineDerivOp, smul_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, ← coe_radonSchwartz hn, fderiv_apply_one_eq_deriv]

open LineDeriv in
/-- **[BDKD07, Lemma 5.2 (ii)]** in coordinates: `R[∂_{x_j} f](n, s) = n_j ∂_s R[f](n, s)`. -/
theorem radonTransform_lineDerivOp_single {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖ = 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), E)) (j : Fin m) (s : ℝ) :
    radonTransform n ⇑(∂_{EuclideanSpace.single j (1 : ℝ)} f : 𝓢(EuclideanSpace ℝ (Fin m), E)) s =
      n j • deriv (radonTransform n f) s := by
  rw [radonTransform_lineDerivOp hn, EuclideanSpace.inner_single_left]
  simp

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]

/-- **The convolution rule** [BDKD07, Lemma 5.2 (iii)] on Schwartz functions:
`R[f₁ ∗ f₂](n, ·) = R[f₁](n, ·) ∗ R[f₂](n, ·)`, for any continuous bilinear `B`. -/
theorem radonSchwartz_convolution (hn : ‖n‖ = 1) (B : E₁ →L[ℂ] E₂ →L[ℂ] E) (f₁ : 𝓢(V, E₁))
    (f₂ : 𝓢(V, E₂)) :
    radonSchwartz n hn (SchwartzMap.convolution B f₁ f₂) =
      SchwartzMap.convolution B (radonSchwartz n hn f₁) (radonSchwartz n hn f₂) := by
  refine schwartz_eq_of_fourier_apply_eq fun q => ?_
  simp only [fourier_radonSchwartz, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply]

/-- **The convolution rule** [BDKD07, Lemma 5.2 (iii)]:
`R[f₁ ∗ f₂](n, s) = (R[f₁](n, ·) ∗ R[f₂](n, ·))(s)` for Schwartz `f₁`, `f₂`. -/
theorem radonTransform_convolution (hn : ‖n‖ = 1) (B : E₁ →L[ℂ] E₂ →L[ℂ] E) (f₁ : 𝓢(V, E₁))
    (f₂ : 𝓢(V, E₂)) (s : ℝ) :
    radonTransform n (f₁ ⋆[B] f₂) s =
      (radonTransform n f₁ ⋆[B] radonTransform n f₂) s := by
  rw [← coe_radonSchwartz hn, ← coe_radonSchwartz hn,
    ← SchwartzMap.convolution_apply, ← radonSchwartz_convolution, radonSchwartz_apply]
  congr 1
  funext x
  exact (SchwartzMap.convolution_apply B f₁ f₂ x).symm

end ClassicalAnalysis
