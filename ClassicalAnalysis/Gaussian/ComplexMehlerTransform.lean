/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.ComplexMehlerKernel
public import ClassicalAnalysis.Operator.HilbertSumMultiplier
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Mehler's integral operator and the multiplier `w^𝓝`

For Mehler's kernel `K_w` of `ClassicalAnalysis/Gaussian/ComplexMehlerKernel.lean`, `|w| ≤ 1`,
`w² ≠ 1`, and functions with values in a complex Hilbert space `E`:

* `complexMehlerTransform` — **`S_w f(y) = ∫ K_w(y, x) f(x) dx`**, bounded by
  `|c_w| e^{−δ|y|²} ‖f‖₁` (`norm_complexMehlerTransform_le`), continuous, and in `L²` for `|w| < 1`
  (`memLp_complexMehlerTransform`);
* `integral_inner_complexMehlerTransform` — **the adjoint of `S_w` is `S_{w̄}`**:
  `∫ ⟪g, S_w f⟫ = ∫ ⟪S_{w̄} g, f⟫` for `f, g ∈ L¹`, by Fubini;
* `tendsto_hilbertSumMultiplier` — multipliers of an internal Hilbert sum depend continuously on
  the multiplier; `eq_of_forall_inner_eq_of_isHilbertSum`;
* `IsComplexMehlerEigen`, `complexMehlerMultiplier` — for a Hilbert sum `L²(V; E) = ⨁̂ᵢ Wᵢ` whose
  pieces consist of eigenfunctions of every `S_w` with eigenvalue `w^{Nᵢ}`, the multiplier
  `w^𝓝 = ∑ᵢ w^{Nᵢ} Pᵢ`;
* `complexMehlerMultiplier_eq_toLp`, `complexMehlerMultiplier_ae_eq` — **`w^𝓝 f = S_w f`** for every
  `f ∈ L¹ ∩ L²`: for `|w| < 1` by comparing inner products against each piece, for `|w| = 1`,
  `w² ≠ 1`, by the limit `r → 1⁻` of `S_{rw}`, in `L²` along a subsequence almost everywhere and
  pointwise by dominated convergence.

At `w = e^{−iα}` this is the integral representation of the fractional Fourier transform. Clifford-free.
See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

namespace ClassicalAnalysis

section Transform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem norm_mehlerConst_eq (w : ℂ) :
    ‖mehlerConst V w‖ = (Real.pi * ‖1 - w ^ 2‖) ^ (-(finrank ℝ V : ℝ) / 2) := by
  rw [mehlerConst, show (-(finrank ℝ V : ℂ) / 2) = ((-(finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_real, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

variable (V) in
theorem continuousAt_mehlerConst {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) :
    ContinuousAt (fun w : ℂ => mehlerConst V w) w := by
  have hs : (Real.pi : ℂ) * (1 - w ^ 2) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    rw [Complex.re_ofReal_mul]; exact mul_pos Real.pi_pos (re_one_sub_sq_pos hw hw2)
  unfold mehlerConst
  exact (continuousAt_cpow_const hs).comp (f := fun w : ℂ => (Real.pi : ℂ) * (1 - w ^ 2)) (x := w)
    (by fun_prop)

/-- `w ↦ K_w(y, x)` is continuous at every `w` with `|w| ≤ 1`, `w² ≠ 1`. -/
theorem continuousAt_complexMehlerKernel_param {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) (y x : V) :
    ContinuousAt (fun w => complexMehlerKernel V w y x) w := by
  have hne := one_sub_sq_ne_zero hw hw2
  have h1 := continuousAt_mehlerConst V hw hw2
  have h2 : ContinuousAt (fun w : ℂ => (1 - w ^ 2)) w := by fun_prop
  unfold complexMehlerKernel
  refine h1.mul (Complex.continuous_exp.continuousAt.comp ?_)
  exact ((ContinuousAt.div (by fun_prop) h2 hne).sub continuousAt_const)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (V) in
/-- **Mehler's integral operator** `S_w f(y) = ∫ K_w(y, x) f(x) dx`. -/
def complexMehlerTransform (w : ℂ) (f : V → E) (y : V) : E :=
  ∫ x, complexMehlerKernel V w y x • f x

/-- `|S_w f(y)| ≤ |c_w| e^{−δ|y|²} ‖f‖₁`. -/
theorem norm_complexMehlerTransform_le {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) {f : V → E}
    (hf : Integrable f) (y : V) :
    ‖complexMehlerTransform V w f y‖ ≤
      ‖mehlerConst V w‖ * Real.exp (-(mehlerDelta w * ‖y‖ ^ 2)) * ∫ x, ‖f x‖ := by
  rw [complexMehlerTransform, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  gcongr
  refine (norm_complexMehlerKernel_le hw hw2 y x).trans ?_
  gcongr
  · exact mehlerDelta_nonneg hw
  · nlinarith [sq_nonneg ‖x‖]

theorem continuous_complexMehlerTransform {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) {f : V → E}
    (hf : Integrable f) : Continuous (complexMehlerTransform V w f) := by
  refine continuous_of_dominated (bound := fun x => ‖mehlerConst V w‖ * ‖f x‖)
    (fun y => (integrable_complexMehlerKernel_smul hw hw2 y hf).aestronglyMeasurable)
    (fun y => Eventually.of_forall fun x => ?_) (hf.norm.const_mul _)
    (Eventually.of_forall fun x => ?_)
  · rw [norm_smul]; gcongr; exact norm_complexMehlerKernel_le_const hw hw2 y x
  · exact ((continuous_complexMehlerKernel w).comp
      (Continuous.prodMk continuous_id continuous_const)).smul continuous_const

omit [NormedSpace ℂ E] in
/-- `e^{−δ|y|²} ∈ L²` for `δ > 0`. -/
theorem memLp_exp_neg_mul_norm_sq {δ : ℝ} (hδ : 0 < δ) :
    MemLp (fun y : V => Real.exp (-(δ * ‖y‖ ^ 2))) 2 := by
  have hc : Continuous fun y : V => Real.exp (-(δ * ‖y‖ ^ 2)) := by fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
    (b := ((2 * δ : ℝ) : ℂ)) (by simpa using hδ) 0 0).norm
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero]
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  push_cast; ring_nf

/-- For `|w| < 1`, `S_w f ∈ L²` for every `f ∈ L¹`. -/
theorem memLp_complexMehlerTransform {w : ℂ} (hw : ‖w‖ < 1) {f : V → E} (hf : Integrable f) :
    MemLp (complexMehlerTransform V w f) 2 := by
  have hw2 : w ^ 2 ≠ 1 := fun h => one_sub_sq_ne_zero_of_norm_lt hw (by rw [h, sub_self])
  have hδ := mehlerDelta_pos hw
  set C := ‖mehlerConst V w‖ * ∫ x, ‖f x‖
  have hg : MemLp (fun y : V => C * Real.exp (-(mehlerDelta w * ‖y‖ ^ 2))) 2 :=
    (memLp_exp_neg_mul_norm_sq hδ).const_mul C
  refine hg.of_le (continuous_complexMehlerTransform hw.le hw2 hf).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (norm_complexMehlerTransform_le hw.le hw2 hf y).trans (le_of_eq ?_)
  simp only [C]; ring

/-- For `|w| < 1`, the kernel `z ↦ K_w(z, x) v` lies in `L²`. -/
theorem memLp_complexMehlerKernel_smul {w : ℂ} (hw : ‖w‖ < 1) (x : V) (v : E) :
    MemLp (fun z => complexMehlerKernel V w z x • v) 2 := by
  have hw2 : w ^ 2 ≠ 1 := fun h => one_sub_sq_ne_zero_of_norm_lt hw (by rw [h, sub_self])
  have hδ := mehlerDelta_pos hw
  refine ((memLp_exp_neg_mul_norm_sq hδ).const_mul (‖mehlerConst V w‖ * ‖v‖)).of_le
    (((continuous_complexMehlerKernel w).comp (Continuous.prodMk continuous_id continuous_const)).smul
      continuous_const).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_right_comm]
  gcongr
  refine (norm_complexMehlerKernel_le hw.le hw2 z x).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖x‖])) (norm_nonneg _)

/-- `‖K_w(·, x) v‖_{L²} ≤ |c_w| |v| ‖e^{−δ|·|²}‖_{L²}`, uniformly in `x`. -/
theorem norm_toLp_complexMehlerKernel_smul_le {w : ℂ} (hw : ‖w‖ < 1) (x : V) (v : E) :
    ‖(memLp_complexMehlerKernel_smul hw x v).toLp _‖ ≤
      ‖mehlerConst V w‖ * ‖v‖ * ‖(memLp_exp_neg_mul_norm_sq (V := V) (mehlerDelta_pos hw)).toLp _‖ := by
  have hw2 : w ^ 2 ≠ 1 := fun h => one_sub_sq_ne_zero_of_norm_lt hw (by rw [h, sub_self])
  rw [← norm_smul_of_nonneg (by positivity : 0 ≤ ‖mehlerConst V w‖ * ‖v‖)]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [(memLp_complexMehlerKernel_smul hw x v).coeFn_toLp,
    Lp.coeFn_smul (‖mehlerConst V w‖ * ‖v‖) ((memLp_exp_neg_mul_norm_sq (V := V) (mehlerDelta_pos hw)).toLp _),
    (memLp_exp_neg_mul_norm_sq (V := V) (mehlerDelta_pos hw)).coeFn_toLp] with z h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_right_comm]
  gcongr
  refine (norm_complexMehlerKernel_le hw.le hw2 z x).trans ?_
  have hδ := mehlerDelta_pos hw
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ‖x‖])) (norm_nonneg _)

end Transform

section Pairing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The adjoint of `S_w` is `S_{w̄}`**: `∫ ⟪g(y), S_w f(y)⟫ dy = ∫ ⟪S_{w̄} g(x), f(x)⟫ dx` for
integrable `f`, `g`. -/
theorem integral_inner_complexMehlerTransform {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1) {f g : V → E}
    (hf : Integrable f) (hg : Integrable g) :
    ∫ y, inner ℂ (g y) (complexMehlerTransform V w f y) =
      ∫ x, inner ℂ (complexMehlerTransform V (conj w) g x) (f x) := by
  have hw' : ‖conj w‖ ≤ 1 := by rwa [Complex.norm_conj]
  have hw2' : conj w ^ 2 ≠ 1 := by rw [← map_pow, Ne, map_eq_one_iff _ (RingHom.injective _)]; exact hw2
  have hF : Integrable (fun p : V × V => complexMehlerKernel V w p.1 p.2 * inner ℂ (g p.1) (f p.2))
      (volume.prod volume) := by
    refine ((hg.norm.mul_prod hf.norm).const_mul ‖mehlerConst V w‖).mono' ?_
      (Eventually.of_forall fun p => ?_)
    · exact (continuous_complexMehlerKernel w).aestronglyMeasurable.mul
        (hg.aestronglyMeasurable.comp_fst.inner hf.aestronglyMeasurable.comp_snd)
    · rw [norm_mul]
      exact mul_le_mul (norm_complexMehlerKernel_le_const hw hw2 _ _) (norm_inner_le_norm _ _)
        (norm_nonneg _) (norm_nonneg _)
  have lhs : ∀ y, inner ℂ (g y) (complexMehlerTransform V w f y) =
      ∫ x, complexMehlerKernel V w y x * inner ℂ (g y) (f x) := by
    intro y
    rw [complexMehlerTransform, ← integral_inner (integrable_complexMehlerKernel_smul hw hw2 y hf)]
    simp only [inner_smul_right]
  have rhs : ∀ x, inner ℂ (complexMehlerTransform V (conj w) g x) (f x) =
      ∫ y, complexMehlerKernel V w y x * inner ℂ (g y) (f x) := by
    intro x
    rw [← inner_conj_symm, complexMehlerTransform,
      ← integral_inner (integrable_complexMehlerKernel_smul hw' hw2' x hg), ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [inner_smul_right, map_mul, inner_conj_symm]
    rw [conj_complexMehlerKernel hw' hw2', Complex.conj_conj, complexMehlerKernel_comm]
  simp_rw [lhs, rhs]
  exact integral_integral_swap hF

end Pairing

section HilbertSum

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {W : ι → Submodule ℂ H} [∀ i, (W i).HasOrthogonalProjection]
  (hW : IsHilbertSum ℂ (fun i => W i) fun i => (W i).subtypeₗᵢ)
include hW

/-- Two vectors of a Hilbert sum with the same inner products against every piece are equal. -/
theorem eq_of_forall_inner_eq_of_isHilbertSum {a b : H}
    (h : ∀ i, ∀ v ∈ W i, inner ℂ v a = inner ℂ v b) : a = b := by
  rw [← sub_eq_zero]
  have hs := hasSum_starProjection_of_isHilbertSum hW (a - b)
  have h0 : ∀ i, (W i).starProjection (a - b) = 0 := fun i =>
    (Submodule.starProjection_apply_eq_zero_iff _).2 fun v hv => by
      rw [inner_sub_right, h i v hv, sub_self]
  simp only [h0] at hs
  exact hs.unique hasSum_zero

/-- **Multipliers depend continuously on the multiplier**: if `cᵢ(a) → cᵢ` for every `i`, all
bounded by `1`, then `T_{c(a)} x → T_c x`. -/
theorem tendsto_hilbertSumMultiplier {α : Type*} {l : Filter α} {c : α → ι → ℂ} {c₀ : ι → ℂ}
    (hc : ∀ a i, ‖c a i‖ ≤ 1) (hc₀ : ∀ i, ‖c₀ i‖ ≤ 1)
    (h : ∀ i, Tendsto (fun a => c a i) l (𝓝 (c₀ i))) (x : H) :
    Tendsto (fun a => hilbertSumMultiplier hW (hc a) x) l (𝓝 (hilbertSumMultiplier hW hc₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd : ∀ a i, ‖c a i - c₀ i‖ ≤ 2 := fun a i =>
    (norm_sub_le _ _).trans (by linarith [hc a i, hc₀ i])
  have heq : ∀ a, hilbertSumMultiplier hW (hc a) x - hilbertSumMultiplier hW hc₀ x =
      ∑' i, (c a i - c₀ i) • (W i).starProjection x := fun a => by
    rw [hilbertSumMultiplier_apply, hilbertSumMultiplier_apply, ← Summable.tsum_sub
      (summable_smul_starProjection hW (hc a) x) (summable_smul_starProjection hW hc₀ x)]
    simp only [sub_smul]
  have hsq : ∀ a, ‖hilbertSumMultiplier hW (hc a) x - hilbertSumMultiplier hW hc₀ x‖ ^ 2 =
      ∑' i, ‖c a i - c₀ i‖ ^ 2 * ‖(W i).starProjection x‖ ^ 2 := fun a => by
    rw [heq]; exact (hasSum_norm_sq_smul_starProjection hW (hd a) x).tsum_eq.symm
  have hP := (hasSum_norm_sq_starProjection_of_isHilbertSum hW x).summable
  have h2 : Tendsto (fun a => ∑' i, ‖c a i - c₀ i‖ ^ 2 * ‖(W i).starProjection x‖ ^ 2) l (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := l)
      (f := fun a i => ‖c a i - c₀ i‖ ^ 2 * ‖(W i).starProjection x‖ ^ 2)
      (g := fun _ => (0 : ℝ)) (hP.mul_left 4) (fun i => ?_) (Eventually.of_forall fun a i => ?_)
    · simpa using this
    · have : Tendsto (fun a => ‖c a i - c₀ i‖) l (𝓝 0) := by
        rw [← tendsto_iff_norm_sub_tendsto_zero]; exact h i
      simpa using (this.pow 2).mul_const (‖(W i).starProjection x‖ ^ 2)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      calc ‖c a i - c₀ i‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hd a i) 2
        _ = 4 := by norm_num
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero] at h3
  refine h3.congr fun a => ?_
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end HilbertSum

section Identification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (V) in
/-- `v ∈ L²(V; E)` is an eigenfunction of every `S_w`, `|w| ≤ 1`, `w² ≠ 1`, with eigenvalue `wⁿ`,
through an integrable representative. -/
def IsComplexMehlerEigen (v : Lp E 2 (volume : Measure V)) (n : ℕ) : Prop :=
  ∃ g : V → E, Integrable g ∧ (v : V → E) =ᵐ[volume] g ∧
    ∀ w : ℂ, ‖w‖ ≤ 1 → w ^ 2 ≠ 1 → ∀ x, complexMehlerTransform V w g x = w ^ n • g x

omit [CompleteSpace E] in
theorem isComplexMehlerEigen_zero (n : ℕ) : IsComplexMehlerEigen V (0 : Lp E 2 volume) n :=
  ⟨0, integrable_zero _ _ _, Lp.coeFn_zero _ _ _, fun w _ _ x => by
    simp [complexMehlerTransform]⟩

omit [CompleteSpace E] in
theorem IsComplexMehlerEigen.add {u v : Lp E 2 (volume : Measure V)} {n : ℕ}
    (hu : IsComplexMehlerEigen V u n) (hv : IsComplexMehlerEigen V v n) :
    IsComplexMehlerEigen V (u + v) n := by
  obtain ⟨g, hg, hug, hgw⟩ := hu
  obtain ⟨h, hh, hvh, hhw⟩ := hv
  refine ⟨g + h, hg.add hh, (Lp.coeFn_add u v).trans (hug.add hvh), fun w hw hw2 x => ?_⟩
  have e : complexMehlerTransform V w (g + h) x =
      complexMehlerTransform V w g x + complexMehlerTransform V w h x := by
    simp only [complexMehlerTransform, Pi.add_apply, smul_add]
    exact integral_add (integrable_complexMehlerKernel_smul hw hw2 x hg)
      (integrable_complexMehlerKernel_smul hw hw2 x hh)
  rw [e, hgw w hw hw2, hhw w hw hw2, Pi.add_apply, smul_add]

omit [CompleteSpace E] in
theorem IsComplexMehlerEigen.smul {v : Lp E 2 (volume : Measure V)} {n : ℕ}
    (hv : IsComplexMehlerEigen V v n) (c : ℂ) : IsComplexMehlerEigen V (c • v) n := by
  obtain ⟨g, hg, hvg, hgw⟩ := hv
  refine ⟨c • g, hg.smul c, (Lp.coeFn_smul c v).trans (hvg.mono fun x hx => by
    simp [hx]), fun w hw hw2 x => ?_⟩
  have e : complexMehlerTransform V w (c • g) x = c • complexMehlerTransform V w g x := by
    simp only [complexMehlerTransform, Pi.smul_apply, smul_comm _ c]
    exact integral_smul c _
  rw [e, hgw w hw hw2, Pi.smul_apply, smul_comm]

variable {ι : Type*} {W : ι → Submodule ℂ (Lp E 2 (volume : Measure V))}
  [∀ i, (W i).HasOrthogonalProjection]
  (hW : IsHilbertSum ℂ (fun i => W i) fun i => (W i).subtypeₗᵢ) (N : ι → ℕ)

theorem norm_pow_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) : ‖w ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw

/-- **`w^𝓝`**: the multiplier `w^{Nᵢ}` of the Hilbert sum, `|w| ≤ 1`. -/
def complexMehlerMultiplier (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Lp E 2 (volume : Measure V) →L[ℂ] Lp E 2 (volume : Measure V) :=
  hilbertSumMultiplier hW (c := fun i => w ^ N i) (C := 1) fun i => norm_pow_le_one hw (N i)

/-- `w^𝓝 v = w^{Nᵢ} v` on `Wᵢ`. -/
theorem complexMehlerMultiplier_of_mem {w : ℂ} (hw : ‖w‖ ≤ 1) {i : ι} {v : Lp E 2 volume}
    (hv : v ∈ W i) : complexMehlerMultiplier hW N w hw v = w ^ N i • v :=
  hilbertSumMultiplier_of_mem hW _ hv

theorem inner_complexMehlerMultiplier_of_mem {w : ℂ} (hw : ‖w‖ ≤ 1) {i : ι} {v : Lp E 2 volume}
    (hv : v ∈ W i) (u : Lp E 2 volume) :
    inner ℂ v (complexMehlerMultiplier hW N w hw u) = w ^ N i * inner ℂ v u := by
  have hc' : ∀ j, ‖conj (w ^ N j)‖ ≤ 1 := fun j => by rw [Complex.norm_conj]; exact norm_pow_le_one hw _
  rw [← inner_conj_symm, complexMehlerMultiplier, inner_hilbertSumMultiplier hW _ hc' u v,
    hilbertSumMultiplier_of_mem hW hc' hv, inner_smul_right, map_mul, inner_conj_symm,
    Complex.conj_conj]

include hW in
/-- **`S_w = w^𝓝` for `|w| < 1`**: if every piece consists of eigenfunctions of the `S_w` with
eigenvalue `w^{Nᵢ}`, then `w^𝓝 f = S_w f` for every `f ∈ L¹ ∩ L²`. -/
theorem complexMehlerMultiplier_eq_toLp {w : ℂ} (hw : ‖w‖ < 1)
    (hE : ∀ i, ∀ v ∈ W i, IsComplexMehlerEigen V v (N i)) {f : V → E} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    complexMehlerMultiplier hW N w hw.le (hf2.toLp f) = (memLp_complexMehlerTransform hw hf1).toLp _ := by
  have hw2 : w ^ 2 ≠ 1 := fun h => one_sub_sq_ne_zero_of_norm_lt hw (by rw [h, sub_self])
  have hw' : ‖conj w‖ ≤ 1 := by rw [Complex.norm_conj]; exact hw.le
  have hw2' : conj w ^ 2 ≠ 1 := by rw [← map_pow, Ne, map_eq_one_iff _ (RingHom.injective _)]; exact hw2
  refine (eq_of_forall_inner_eq_of_isHilbertSum hW fun i v hv => ?_).symm
  obtain ⟨g, hg, hvg, hgw⟩ := hE i v hv
  rw [inner_complexMehlerMultiplier_of_mem hW N hw.le hv, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  have e1 : ∫ a, inner ℂ (v a) (((memLp_complexMehlerTransform hw hf1).toLp _ : V → E) a) =
      ∫ a, inner ℂ (g a) (complexMehlerTransform V w f a) := by
    refine integral_congr_ae ?_
    filter_upwards [hvg, MemLp.coeFn_toLp (memLp_complexMehlerTransform hw hf1)] with a h1 h2
    rw [h1, h2]
  have e2 : ∫ a, inner ℂ (v a) ((hf2.toLp f : V → E) a) = ∫ a, inner ℂ (g a) (f a) := by
    refine integral_congr_ae ?_
    filter_upwards [hvg, hf2.coeFn_toLp] with a h1 h2
    rw [h1, h2]
  rw [e1, e2, integral_inner_complexMehlerTransform hw.le hw2 hf1 hg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [hgw _ hw' hw2' x, inner_smul_left, ← map_pow, Complex.conj_conj]

include hW in
/-- **`S_w = w^𝓝` on the closed disc minus `±1`**: if every piece consists of eigenfunctions of
the `S_w` with eigenvalue `w^{Nᵢ}`, then `w^𝓝 f = S_w f` almost everywhere for every
`f ∈ L¹ ∩ L²`, `|w| ≤ 1`, `w² ≠ 1`; for `|w| = 1` by the limit `r → 1⁻` of `S_{rw}`. -/
theorem complexMehlerMultiplier_ae_eq {w : ℂ} (hw : ‖w‖ ≤ 1) (hw2 : w ^ 2 ≠ 1)
    (hE : ∀ i, ∀ v ∈ W i, IsComplexMehlerEigen V v (N i)) {f : V → E} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    (complexMehlerMultiplier hW N w hw (hf2.toLp f) : V → E) =ᵐ[volume] complexMehlerTransform V w f := by
  rcases hw.lt_or_eq with hlt | heq
  · rw [complexMehlerMultiplier_eq_toLp hW N hlt hE hf1 hf2]
    exact MemLp.coeFn_toLp _
  set r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    simp only [r]; rw [sub_nonneg, div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hr1 : ∀ n, r n < 1 := fun n => by simp only [r]; have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                                         linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h2
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    rw [sub_zero] at h3
    exact h3
  set wn : ℕ → ℂ := fun n => (r n : ℂ) * w
  have hwn : ∀ n, ‖wn n‖ < 1 := fun n => by
    simp only [wn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr0 n), heq,
      mul_one]
    exact hr1 n
  have hwnt : Tendsto wn atTop (𝓝 w) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp hrt).mul_const w
  -- the `L²` limit
  have hL2 : Tendsto (fun n => complexMehlerMultiplier hW N (wn n) (hwn n).le (hf2.toLp f)) atTop
      (𝓝 (complexMehlerMultiplier hW N w hw (hf2.toLp f))) :=
    tendsto_hilbertSumMultiplier hW _ _ (fun i => (hwnt.pow (N i))) _
  -- the pointwise limit
  have hpt : ∀ y, Tendsto (fun n => complexMehlerTransform V (wn n) f y) atTop
      (𝓝 (complexMehlerTransform V w f y)) := by
    intro y
    have hc := (continuousAt_mehlerConst V hw hw2).tendsto.comp hwnt
    have hev : ∀ᶠ n in atTop, ‖mehlerConst V (wn n)‖ ≤ ‖mehlerConst V w‖ + 1 :=
      (hc.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun n hn => hn.le
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (‖mehlerConst V w‖ + 1) * ‖f x‖)
      (Eventually.of_forall fun n => (integrable_complexMehlerKernel_smul (hwn n).le
        (fun h => one_sub_sq_ne_zero_of_norm_lt (hwn n) (by rw [h, sub_self])) y hf1).aestronglyMeasurable)
      (hev.mono fun n hn => Eventually.of_forall fun x => ?_) (hf1.norm.const_mul _)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_smul]
      gcongr
      exact (norm_complexMehlerKernel_le_const (hwn n).le
        (fun h => one_sub_sq_ne_zero_of_norm_lt (hwn n) (by rw [h, sub_self])) y x).trans hn
    · exact (((continuousAt_complexMehlerKernel_param hw hw2 y x).tendsto.comp hwnt).smul_const (f x))
  -- the subsequence
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) hL2).exists_seq_tendsto_ae
  have hall : ∀ᵐ y ∂(volume : Measure V), ∀ n,
      (complexMehlerMultiplier hW N (wn n) (hwn n).le (hf2.toLp f) : V → E) y =
        complexMehlerTransform V (wn n) f y :=
    ae_all_iff.2 fun n => by
      rw [complexMehlerMultiplier_eq_toLp hW N (hwn n) hE hf1 hf2]
      exact MemLp.coeFn_toLp _
  filter_upwards [hae, hall] with y h1 h2
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 ((hpt y).comp hns.tendsto_atTop)

end Identification

end ClassicalAnalysis
