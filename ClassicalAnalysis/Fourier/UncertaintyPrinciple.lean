/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.UnitaryFourier
public import ClassicalAnalysis.HermiteTransform.HermiteTransformMulti

/-!
# The uncertainty principle along a direction, and Gaussian moments

For Schwartz functions `f ∈ 𝓢(V, H)` on a finite-dimensional real inner product space `V`, with values in a
complex Hilbert space `H`, and the unitary Fourier transform `F` (`ClassicalAnalysis/Fourier/UnitaryFourier.lean`):

* `integral_norm_sq_le_two_mul_integral` — `∫ ‖f‖² ≤ 2 ∫ |⟨x, v⟩| ‖f(x)‖ ‖∂_v f(x)‖` for a unit vector `v`,
  by integration by parts, `∫ ⟨x, v⟩⟪f, ∂_v f⟫ + conj = −∫ ‖f‖²`;
* `integral_norm_sq_lineDerivOp_eq` — `∫ ‖∂_v f‖² = ∫ ⟨y, v⟩² ‖F f(y)‖²`, by Plancherel;
* `sq_integral_norm_sq_le` — **the uncertainty principle along `v`**:
  `(∫ ‖f‖²)² ≤ 4 ∫ ⟨x, v⟩² ‖f(x)‖² · ∫ ⟨y, v⟩² ‖F f(y)‖²`;
* `spreadSq f v c` — the spread `(∫ (⟨x, v⟩ − c)² ‖f(x)‖²)/∫ ‖f‖²` of the energy distribution `‖f‖²` along `v`
  about `c`; `spreadSq_mul_spreadSq_fourier_ge` — `Δ_v(f)² Δ_v(F f)² ≥ 1/4` for `f ≠ 0`, the spreads taken about
  `0`;
* the Gaussian moments on the line: `integral_exp_neg_mul_sq_sub`, `integral_mul_exp_neg_mul_sq_sub`,
  `integral_sq_mul_exp_neg_mul_sq_sub` — `∫ e^{−b(t−c)²} = √(π/b)`, `∫ t e^{−b(t−c)²} = c √(π/b)`,
  `∫ t² e^{−b(t−c)²} = (1/(2b) + c²) √(π/b)`, through `d/dt (t e^{−bt²}) = e^{−bt²} − 2bt² e^{−bt²}`;
  `integral_sq_sub_mul_exp_neg_mul_sq_sub` — `∫ (t − c)² e^{−b(t−c)²} = √(π/b)/(2b)`;
* `spreadSq_gaussian_line`, `spreadSq_gaussian_plane` — the spreads of `e^{−b(t−c)²}` on the line and of
  `e^{−b|x−c|²}` on the plane along a coordinate, about `0` and about the centre.

Classical (Heisenberg, Weyl; the Clifford-algebra-valued two-dimensional form as in Daugman's relation).
See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Real
open scoped RealInnerProductSpace
open LineDeriv

namespace ClassicalAnalysis

section Uncertainty

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The inner product of two Schwartz functions is integrable. -/
theorem integrable_inner_schwartz (f g : 𝓢(V, H)) :
    Integrable fun x => inner ℂ (f x) (g x) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (f.toLp 2) (g.toLp 2)).congr ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x h1 h2
  rw [h1, h2]

omit [CompleteSpace H] in
/-- `∫ ‖f‖² ≤ 2 ∫ |⟨x, v⟩| ‖f(x)‖ ‖∂_v f(x)‖` for a unit vector `v`: integration by parts gives
`∫ ⟨x, v⟩⟪f, ∂_v f⟫ + conj = −∫ ‖f‖²`. -/
theorem integral_norm_sq_le_two_mul_integral (f : 𝓢(V, H)) {v : V} (hv : ⟪v, v⟫ = 1) :
    ∫ x, ‖f x‖ ^ 2 ≤ 2 * ∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ := by
  have hu : (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  set g := smulLeftCLM H (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)) f with hgdef
  have hg : ∀ x, g x = ((⟪x, v⟫ : ℝ) : ℂ) • f x := fun x => smulLeftCLM_apply_apply hu f x
  have hdg : ∀ x, ∂_{v} g x = ((⟪x, v⟫ : ℝ) : ℂ) • ∂_{v} f x + f x := by
    intro x
    rw [hgdef, lineDerivOp_smulLeftCLM_inner v v f]
    simp only [add_apply, smul_apply, smulLeftCLM_apply_apply hu, hv]
    simp
  have h1 := integral_inner_lineDerivOp_right g f v
  -- `⟪∂_v g, f⟫ = ⟪∂_v f, g⟫ + ‖f‖²`
  have h2 : ∀ x, inner ℂ (∂_{v} g x) (f x) =
      inner ℂ (∂_{v} f x) (g x) + ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [hdg, hg, inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K]
    simp
  have i1 := integrable_inner_schwartz (∂_{v} f) g
  have i2 : Integrable fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
    ((f.memLp 2).integrable_norm_pow two_ne_zero).ofReal
  simp_rw [h2] at h1
  rw [integral_add i1 i2, integral_complex_ofReal] at h1
  have hconj : (∫ x, inner ℂ (∂_{v} f x) (g x)) = starRingEnd ℂ (∫ x, inner ℂ (g x) (∂_{v} f x)) := by
    rw [← integral_conj]
    congr 1
    funext x
    rw [inner_conj_symm]
  rw [hconj] at h1
  set I := ∫ x, inner ℂ (g x) (∂_{v} f x)
  have hre : 2 * I.re = -∫ x, ‖f x‖ ^ 2 := by
    have := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.neg_re, Complex.conj_re, Complex.ofReal_re] at this
    linarith
  have hI : ‖I‖ ≤ ∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_ (Filter.Eventually.of_forall fun x => ?_))
    · refine (((g.memLp 2).norm).integrable_mul ((∂_{v} f).memLp 2).norm).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, hg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    · refine (norm_inner_le_norm _ _).trans_eq ?_
      simp only [hg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have := Complex.abs_re_le_norm I
  have h3 := neg_abs_le I.re
  linarith

/-- `∫ ‖∂_v f‖² = ∫ ⟨y, v⟩² ‖F f(y)‖²`, by Plancherel and `F[∂_v f] = i⟨y, v⟩ F f`. -/
theorem integral_norm_sq_lineDerivOp_eq (f : 𝓢(V, H)) (v : V) :
    ∫ x, ‖∂_{v} f x‖ ^ 2 = ∫ y, ⟪y, v⟫ ^ 2 * ‖unitaryFourier V H f y‖ ^ 2 := by
  have hu : (fun y : V => ((⟪y, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [← integral_norm_sq_unitaryFourier, unitaryFourier_lineDerivOp]
  congr 1
  funext y
  simp only [smul_apply, smulLeftCLM_apply_apply hu, norm_smul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **The uncertainty principle along a unit vector `v`**:
`(∫ ‖f‖²)² ≤ 4 ∫ ⟨x, v⟩² ‖f(x)‖² · ∫ ⟨y, v⟩² ‖F f(y)‖²`. -/
theorem sq_integral_norm_sq_le (f : 𝓢(V, H)) {v : V} (hv : ⟪v, v⟫ = 1) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤
      4 * (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) * ∫ y, ⟪y, v⟫ ^ 2 * ‖unitaryFourier V H f y‖ ^ 2 := by
  have hu : (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  set g := smulLeftCLM H (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)) f
  have hg : ∀ x, ‖g x‖ = |⟪x, v⟫| * ‖f x‖ := fun x => by
    rw [smulLeftCLM_apply_apply hu, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h0 := integral_norm_sq_le_two_mul_integral f hv
  have hcs := integral_mul_sq_le (μ := volume) (g.memLp 2).norm ((∂_{v} f).memLp 2).norm
  simp only [hg] at hcs
  have e1 : ∫ x, (|⟪x, v⟫| * ‖f x‖) ^ 2 = ∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2 := by
    congr 1; funext x; rw [mul_pow, sq_abs]
  rw [e1, integral_norm_sq_lineDerivOp_eq] at hcs
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  calc (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (2 * ∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖) ^ 2 :=
        pow_le_pow_left₀ hnn h0 2
    _ = 4 * (∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖) ^ 2 := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcs (by norm_num)

/-- **The spread of the energy distribution `‖f‖²` along `v` about `c`**:
`(∫ (⟨x, v⟩ − c)² ‖f(x)‖²)/∫ ‖f(x)‖²`; about the mean it is the variance. -/
def spreadSq (f : V → H) (v : V) (c : ℝ) : ℝ :=
  (∫ x, (⟪x, v⟫ - c) ^ 2 * ‖f x‖ ^ 2) / ∫ x, ‖f x‖ ^ 2

/-- **The uncertainty principle for the spreads**: `Δ_v(f)² Δ_v(F f)² ≥ 1/4` for `f ≠ 0`, the spreads
about `0`. -/
theorem spreadSq_mul_spreadSq_fourier_ge (f : 𝓢(V, H)) (hf : f ≠ 0) {v : V} (hv : ⟪v, v⟫ = 1) :
    1 / 4 ≤ spreadSq f v 0 * spreadSq (unitaryFourier V H f) v 0 := by
  have hpos : 0 < ∫ x, ‖f x‖ ^ 2 := by
    rw [← norm_toLp_two_sq]
    refine pow_pos (norm_pos_iff.2 fun h => hf ?_) 2
    refine (SchwartzMap.injective_toLp (E := V) (F := H) 2 volume) ?_
    show f.toLp 2 volume = (0 : 𝓢(V, H)).toLp 2 volume
    rw [h]; rfl
  have h := sq_integral_norm_sq_le f hv
  rw [spreadSq, spreadSq, integral_norm_sq_unitaryFourier]
  simp only [sub_zero]
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [h]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem spreadSq_nonneg (f : V → H) (v : V) (c : ℝ) : 0 ≤ spreadSq f v c :=
  div_nonneg (integral_nonneg fun x => by positivity) (integral_nonneg fun x => by positivity)

/-- **The uncertainty principle** `Δx Δy ≥ 1/2` along a unit vector, `Δ` the square roots of the spreads. -/
theorem half_le_sqrt_spreadSq_mul (f : 𝓢(V, H)) (hf : f ≠ 0) {v : V} (hv : ⟪v, v⟫ = 1) :
    1 / 2 ≤ √(spreadSq f v 0) * √(spreadSq (unitaryFourier V H f) v 0) := by
  have h2 : (1 : ℝ) / 2 = √(1 / 4) := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← Real.sqrt_mul (spreadSq_nonneg _ _ _), h2]
  exact Real.sqrt_le_sqrt (spreadSq_mul_spreadSq_fourier_ge f hf hv)

/-- **Daugman's relation** in the plane: `Δx₁ Δx₂ Δy₁ Δy₂ ≥ 1/4` for `f ∈ 𝓢(ℝ², H)`, `f ≠ 0`. -/
theorem quarter_le_sqrt_spreadSq_plane (f : 𝓢(EuclideanSpace ℝ (Fin 2), H)) (hf : f ≠ 0) :
    1 / 4 ≤ √(spreadSq f (EuclideanSpace.single 0 1) 0) * √(spreadSq f (EuclideanSpace.single 1 1) 0) *
      √(spreadSq (unitaryFourier _ H f) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (unitaryFourier _ H f) (EuclideanSpace.single 1 1) 0) := by
  have h0 := half_le_sqrt_spreadSq_mul f hf (v := EuclideanSpace.single 0 1) (by simp)
  have h1 := half_le_sqrt_spreadSq_mul f hf (v := EuclideanSpace.single 1 1) (by simp)
  have := mul_le_mul h0 h1 (by norm_num) (le_trans (by norm_num) h0)
  calc (1 : ℝ) / 4 = 1 / 2 * (1 / 2) := by norm_num
    _ ≤ _ := this
    _ = _ := by ring

end Uncertainty

/-! ### Gaussian moments on the line and in the plane -/

section Moments

theorem integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ => t ^ 2 * Real.exp (-b * t ^ 2) := by
  have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using this

/-- `∫ t² e^{−bt²} = √(π/b)/(2b)`. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-b * t ^ 2) = √(π / b) / (2 * b) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => t * Real.exp (-b * t ^ 2))
      (Real.exp (-b * t ^ 2) - 2 * b * (t ^ 2 * Real.exp (-b * t ^ 2))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-b))
    refine ((hasDerivAt_id t).mul h1.exp).congr_deriv ?_
    simp only [id]; ring
  have hi : Integrable fun t : ℝ =>
      Real.exp (-b * t ^ 2) - 2 * b * (t ^ 2 * Real.exp (-b * t ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).sub ((integrable_sq_mul_exp_neg_mul_sq hb).const_mul _)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hi (integrable_mul_exp_neg_mul_sq hb)
  rw [integral_sub (integrable_exp_neg_mul_sq hb) ((integrable_sq_mul_exp_neg_mul_sq hb).const_mul _),
    integral_const_mul, integral_gaussian] at h0
  rw [eq_div_iff (by positivity)]
  linarith

/-- `∫ e^{−b(t−c)²} = √(π/b)`. -/
theorem integral_exp_neg_mul_sq_sub_right (b c : ℝ) :
    ∫ t : ℝ, Real.exp (-b * (t - c) ^ 2) = √(π / b) := by
  rw [integral_sub_right_eq_self (μ := volume) (fun t => Real.exp (-b * t ^ 2)) c, integral_gaussian]

/-- `∫ (t − c)² e^{−b(t−c)²} = √(π/b)/(2b)`. -/
theorem integral_sq_sub_mul_exp_neg_mul_sq_sub_right {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ t : ℝ, (t - c) ^ 2 * Real.exp (-b * (t - c) ^ 2) = √(π / b) / (2 * b) := by
  rw [integral_sub_right_eq_self (μ := volume) (fun t => t ^ 2 * Real.exp (-b * t ^ 2)) c,
    integral_sq_mul_exp_neg_mul_sq hb]

/-- `∫ t e^{−bt²} = 0`. -/
theorem integral_mul_exp_neg_mul_sq_eq_zero (b : ℝ) :
    ∫ t : ℝ, t * Real.exp (-b * t ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => t * Real.exp (-b * t ^ 2)) volume
  simp only [neg_mul, neg_sq, integral_neg] at h
  simp only [neg_mul]
  linarith

/-- `∫ t e^{−b(t−c)²} = c √(π/b)`. -/
theorem integral_mul_exp_neg_mul_sq_sub_right {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ t : ℝ, t * Real.exp (-b * (t - c) ^ 2) = c * √(π / b) := by
  have h := integral_sub_right_eq_self (μ := volume) (fun t => (t + c) * Real.exp (-b * t ^ 2)) c
  simp only [sub_add_cancel] at h
  rw [h]
  have e : (fun t : ℝ => (t + c) * Real.exp (-b * t ^ 2)) =
      fun t => t * Real.exp (-b * t ^ 2) + c * Real.exp (-b * t ^ 2) := by
    funext t; ring
  rw [e, integral_add (integrable_mul_exp_neg_mul_sq hb) ((integrable_exp_neg_mul_sq hb).const_mul c),
    integral_const_mul, integral_gaussian, integral_mul_exp_neg_mul_sq_eq_zero, zero_add]

theorem integrable_exp_neg_mul_sq_sub_right {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable fun t : ℝ => Real.exp (-b * (t - c) ^ 2) :=
  (integrable_exp_neg_mul_sq hb).comp_sub_right c

theorem integrable_sq_mul_exp_neg_mul_sq_sub_right {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable fun t : ℝ => t ^ 2 * Real.exp (-b * (t - c) ^ 2) := by
  have h1 := (integrable_sq_mul_exp_neg_mul_sq hb).comp_sub_right c
  have h2 := (integrable_mul_exp_neg_mul_sq hb).comp_sub_right c
  have h3 := integrable_exp_neg_mul_sq_sub_right hb c
  refine ((h1.add (h2.const_mul (2 * c))).add (h3.const_mul (c ^ 2))).congr
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.add_apply]; ring

/-- `∫ t² e^{−b(t−c)²} = (1/(2b) + c²) √(π/b)`. -/
theorem integral_sq_mul_exp_neg_mul_sq_sub_right {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ t : ℝ, t ^ 2 * Real.exp (-b * (t - c) ^ 2) = (1 / (2 * b) + c ^ 2) * √(π / b) := by
  have h1 := (integrable_sq_mul_exp_neg_mul_sq hb).comp_sub_right c
  have h3 := integrable_exp_neg_mul_sq_sub_right hb c
  have hm : Integrable fun t : ℝ => t * Real.exp (-b * (t - c) ^ 2) := by
    have h2 := (integrable_mul_exp_neg_mul_sq hb).comp_sub_right c
    refine (h2.add (h3.const_mul c)).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]; ring
  have e : (fun t : ℝ => t ^ 2 * Real.exp (-b * (t - c) ^ 2)) = fun t =>
      ((t - c) ^ 2 * Real.exp (-b * (t - c) ^ 2) + 2 * c * (t * Real.exp (-b * (t - c) ^ 2))) -
        c ^ 2 * Real.exp (-b * (t - c) ^ 2) := by
    funext t; ring
  have i12 : Integrable fun t : ℝ =>
      (t - c) ^ 2 * Real.exp (-b * (t - c) ^ 2) + 2 * c * (t * Real.exp (-b * (t - c) ^ 2)) :=
    h1.add (hm.const_mul _)
  have i3 : Integrable fun t : ℝ => c ^ 2 * Real.exp (-b * (t - c) ^ 2) := h3.const_mul _
  have i2 : Integrable fun t : ℝ => 2 * c * (t * Real.exp (-b * (t - c) ^ 2)) := hm.const_mul _
  rw [e, integral_sub i12 i3, integral_add h1 i2,
    integral_const_mul, integral_const_mul, integral_sq_sub_mul_exp_neg_mul_sq_sub_right hb,
    integral_mul_exp_neg_mul_sq_sub_right hb, integral_exp_neg_mul_sq_sub_right]
  have hb' : b ≠ 0 := hb.ne'
  field_simp
  ring

/-- **The spreads of a Gaussian on the line**: for `|f(t)|² = A e^{−b(t−c)²}`, `A ≠ 0`, the spread about
`0` is `1/(2b) + c²` and about `c` it is `1/(2b)`. -/
theorem spreadSq_gaussian_line {b : ℝ} (hb : 0 < b) (c : ℝ) {A : ℝ} (hA : A ≠ 0) {f : ℝ → ℂ}
    (hf : ∀ t, ‖f t‖ ^ 2 = A * Real.exp (-b * (t - c) ^ 2)) :
    spreadSq f 1 0 = 1 / (2 * b) + c ^ 2 ∧ spreadSq f 1 c = 1 / (2 * b) := by
  have hs : 0 < √(π / b) := Real.sqrt_pos.2 (div_pos pi_pos hb)
  have hden : ∫ t, ‖f t‖ ^ 2 = A * √(π / b) := by
    simp_rw [hf]; rw [integral_const_mul, integral_exp_neg_mul_sq_sub_right]
  constructor
  · rw [spreadSq, hden]
    have : ∫ t : ℝ, (⟪t, (1 : ℝ)⟫ - 0) ^ 2 * ‖f t‖ ^ 2 =
        A * ∫ t : ℝ, t ^ 2 * Real.exp (-b * (t - c) ^ 2) := by
      rw [← integral_const_mul]; congr 1; funext t
      rw [hf]; simp only [RCLike.inner_apply, conj_trivial]; simp; ring
    rw [this, integral_sq_mul_exp_neg_mul_sq_sub_right hb]
    field_simp
  · rw [spreadSq, hden]
    have : ∫ t : ℝ, (⟪t, (1 : ℝ)⟫ - c) ^ 2 * ‖f t‖ ^ 2 =
        A * ∫ t : ℝ, (t - c) ^ 2 * Real.exp (-b * (t - c) ^ 2) := by
      rw [← integral_const_mul]; congr 1; funext t
      rw [hf]; simp only [RCLike.inner_apply, conj_trivial]; simp; ring
    rw [this, integral_sq_sub_mul_exp_neg_mul_sq_sub_right hb]
    field_simp

/-- **The mean of a Gaussian energy distribution on the line**: `∫ t |f|²/∫ |f|² = c`. -/
theorem mean_gaussian_line {b : ℝ} (hb : 0 < b) (c : ℝ) {A : ℝ} (hA : A ≠ 0) {f : ℝ → ℂ}
    (hf : ∀ t, ‖f t‖ ^ 2 = A * Real.exp (-b * (t - c) ^ 2)) :
    (∫ t, t * ‖f t‖ ^ 2) / ∫ t, ‖f t‖ ^ 2 = c := by
  have hs : 0 < √(π / b) := Real.sqrt_pos.2 (div_pos pi_pos hb)
  simp_rw [hf]
  rw [integral_const_mul, integral_exp_neg_mul_sq_sub_right]
  have : ∫ t : ℝ, t * (A * Real.exp (-b * (t - c) ^ 2)) = A * (c * √(π / b)) := by
    rw [← integral_mul_exp_neg_mul_sq_sub_right hb, ← integral_const_mul]; congr 1; funext t; ring
  rw [this]
  field_simp

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- `∫_{ℝ²} φ(x₁) ψ(x₂) = ∫ φ ∫ ψ`. -/
theorem integral_plane_mul (φ ψ : ℝ → ℝ) :
    ∫ x : E2, φ (x 0) * ψ (x 1) = (∫ t, φ t) * ∫ t, ψ t := by
  have h := integral_euclideanSpace_prod (m := 2) ![φ, ψ]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  exact h

theorem norm_sub_sq_plane (x c : E2) : ‖x - c‖ ^ 2 = (x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

/-- `∫_{ℝ²} e^{−b|x − c|²} = π/b`. -/
theorem integral_exp_neg_mul_norm_sub_sq_plane (b : ℝ) (c : E2) :
    ∫ x : E2, Real.exp (-b * ‖x - c‖ ^ 2) = √(π / b) * √(π / b) := by
  have e : (fun x : E2 => Real.exp (-b * ‖x - c‖ ^ 2)) =
      fun x => Real.exp (-b * (x 0 - c 0) ^ 2) * Real.exp (-b * (x 1 - c 1) ^ 2) := by
    funext x; rw [norm_sub_sq_plane, ← Real.exp_add]; ring_nf
  rw [e, integral_plane_mul (fun t => Real.exp (-b * (t - c 0) ^ 2))
    (fun t => Real.exp (-b * (t - c 1) ^ 2)), integral_exp_neg_mul_sq_sub_right, integral_exp_neg_mul_sq_sub_right]

/-- **The spreads of a Gaussian in the plane along a coordinate**: for `|f(x)|² = A e^{−b|x−c|²}`, `A ≠ 0`,
the spread along `eⱼ` about `0` is `1/(2b) + cⱼ²` and about `cⱼ` it is `1/(2b)`. -/
theorem spreadSq_gaussian_plane {H : Type*} [NormedAddCommGroup H] {b : ℝ} (hb : 0 < b) (c : E2)
    {A : ℝ} (hA : A ≠ 0) {f : E2 → H} (hf : ∀ x, ‖f x‖ ^ 2 = A * Real.exp (-b * ‖x - c‖ ^ 2)) (j : Fin 2) :
    spreadSq f (EuclideanSpace.single j 1) 0 = 1 / (2 * b) + c j ^ 2 ∧
      spreadSq f (EuclideanSpace.single j 1) (c j) = 1 / (2 * b) := by
  have hs : 0 < √(π / b) := Real.sqrt_pos.2 (div_pos pi_pos hb)
  have hden : ∫ x, ‖f x‖ ^ 2 = A * (√(π / b) * √(π / b)) := by
    simp_rw [hf]; rw [integral_const_mul, integral_exp_neg_mul_norm_sub_sq_plane]
  have hinner : ∀ x : E2, ⟪x, EuclideanSpace.single j 1⟫ = x j := fun x => by
    simp [EuclideanSpace.inner_single_right]
  have key : ∀ d : ℝ, ∫ x : E2, (⟪x, EuclideanSpace.single j 1⟫ - d) ^ 2 * ‖f x‖ ^ 2 =
      A * ((∫ t : ℝ, (t - d) ^ 2 * Real.exp (-b * (t - c j) ^ 2)) * √(π / b)) := by
    intro d
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have e : (fun x : E2 => (⟪x, EuclideanSpace.single 0 1⟫ - d) ^ 2 * ‖f x‖ ^ 2) =
          fun x => A * (((x 0 - d) ^ 2 * Real.exp (-b * (x 0 - c 0) ^ 2)) *
            Real.exp (-b * (x 1 - c 1) ^ 2)) := by
        funext x; rw [hinner, hf, norm_sub_sq_plane, neg_mul, mul_add, neg_add, Real.exp_add]
        simp only [neg_mul]; ring
      rw [e, integral_const_mul, integral_plane_mul (fun t => (t - d) ^ 2 * Real.exp (-b * (t - c 0) ^ 2))
        (fun t => Real.exp (-b * (t - c 1) ^ 2)), integral_exp_neg_mul_sq_sub_right]
    · have e : (fun x : E2 => (⟪x, EuclideanSpace.single 1 1⟫ - d) ^ 2 * ‖f x‖ ^ 2) =
          fun x => A * (Real.exp (-b * (x 0 - c 0) ^ 2) *
            ((x 1 - d) ^ 2 * Real.exp (-b * (x 1 - c 1) ^ 2))) := by
        funext x; rw [hinner, hf, norm_sub_sq_plane, neg_mul, mul_add, neg_add, Real.exp_add]
        simp only [neg_mul]; ring
      rw [e, integral_const_mul, integral_plane_mul (fun t => Real.exp (-b * (t - c 0) ^ 2))
        (fun t => (t - d) ^ 2 * Real.exp (-b * (t - c 1) ^ 2)), integral_exp_neg_mul_sq_sub_right]
      ring
  refine ⟨?_, ?_⟩
  · rw [spreadSq, key, hden]
    simp only [sub_zero]
    rw [integral_sq_mul_exp_neg_mul_sq_sub_right hb]
    field_simp
  · rw [spreadSq, key, hden, integral_sq_sub_mul_exp_neg_mul_sq_sub_right hb]
    field_simp

/-- **The mean of a Gaussian energy distribution in the plane along a coordinate**:
for `|f(x)|² = A e^{−b|x−c|²}`, `A ≠ 0`, `∫ xⱼ |f|²/∫ |f|² = cⱼ`. -/
theorem mean_gaussian_plane {H : Type*} [NormedAddCommGroup H] {b : ℝ} (hb : 0 < b) (c : E2)
    {A : ℝ} (hA : A ≠ 0) {f : E2 → H} (hf : ∀ x, ‖f x‖ ^ 2 = A * Real.exp (-b * ‖x - c‖ ^ 2)) (j : Fin 2) :
    (∫ x, x j * ‖f x‖ ^ 2) / ∫ x, ‖f x‖ ^ 2 = c j := by
  have hs : 0 < √(π / b) := Real.sqrt_pos.2 (div_pos pi_pos hb)
  have hden : ∫ x, ‖f x‖ ^ 2 = A * (√(π / b) * √(π / b)) := by
    simp_rw [hf]; rw [integral_const_mul, integral_exp_neg_mul_norm_sub_sq_plane]
  have hnum : ∫ x : E2, x j * ‖f x‖ ^ 2 = A * ((c j * √(π / b)) * √(π / b)) := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have e : (fun x : E2 => x 0 * ‖f x‖ ^ 2) =
          fun x => A * ((x 0 * Real.exp (-b * (x 0 - c 0) ^ 2)) * Real.exp (-b * (x 1 - c 1) ^ 2)) := by
        funext x; rw [hf, norm_sub_sq_plane, neg_mul, mul_add, neg_add, Real.exp_add]
        simp only [neg_mul]; ring
      rw [e, integral_const_mul, integral_plane_mul (fun t => t * Real.exp (-b * (t - c 0) ^ 2))
        (fun t => Real.exp (-b * (t - c 1) ^ 2)), integral_mul_exp_neg_mul_sq_sub_right hb,
        integral_exp_neg_mul_sq_sub_right]
    · have e : (fun x : E2 => x 1 * ‖f x‖ ^ 2) =
          fun x => A * (Real.exp (-b * (x 0 - c 0) ^ 2) * (x 1 * Real.exp (-b * (x 1 - c 1) ^ 2))) := by
        funext x; rw [hf, norm_sub_sq_plane, neg_mul, mul_add, neg_add, Real.exp_add]
        simp only [neg_mul]; ring
      rw [e, integral_const_mul, integral_plane_mul (fun t => Real.exp (-b * (t - c 0) ^ 2))
        (fun t => t * Real.exp (-b * (t - c 1) ^ 2)), integral_mul_exp_neg_mul_sq_sub_right hb,
        integral_exp_neg_mul_sq_sub_right]
      ring
  rw [hnum, hden]
  field_simp

end Moments

end ClassicalAnalysis
