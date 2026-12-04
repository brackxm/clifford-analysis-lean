/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.QuaternionicGabor

/-!
# The forms of the quaternion Fourier transform, and the quaternion split

For signals with values in `ℍ`, the forms of the quaternion Fourier transform that
[BHS13, §1] recalls:

* `quatExp μ θ = cos θ + μ sin θ` — `e^{μθ}` for a root `μ` of `−1` (`quatExp_eq_exp`);
* `quatFourierErnst` — Ernst and Delsuc's `∫∫ f(t) e^{iω₁t₁} e^{jω₂t₂}`, the two exponentials on the
  right;
* `quatFourierEll` — Ell's two-sided `∫∫ e^{iω₁t₁} f(t) e^{jω₂t₂}`, Bülow and Sommer's `quatFourier`
  up to the scaling and the sign of the frequency (`quatFourierEll_eq_quatFourier`);
* `quatFourierSangwineEll`, `quatFourierLine` — Sangwine and Ell's one-sided transforms
  `∫∫ e^{μ(ω₁t₁ + ω₂t₂)} f(t)` and `∫ e^{μωt} f(t)` with a general root `μ` of `−1`;
* `quatFourierErnst_ofComplex` — for complex signals (values in `ℂ = span {1, i}`) the forms of
  Ernst and Ell agree, the exponentials `e^{iθ}` commuting with the signal;
* `quatExpI_mul_quatExpJ_ne` — the exponentials do not commute with each other, nor with the signal;
* `quatSplitPlus`, `quatSplitMinus` — Hitzer's split `q± = ½(q ± iqj)`: `q = q₊ + q₋`,
  `iq±j = ±q±`, the two parts orthogonal (`quatSplit_add`, `quatSplitPlus_eq`, `quatSplitMinus_eq`,
  `inner_quatSplitPlus_quatSplitMinus`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex Quaternion

namespace ClassicalAnalysis

/-- **`e^{μθ} = cos θ + μ sin θ`** in `ℍ`. -/
def quatExp (μ : ℍ[ℝ]) (θ : ℝ) : ℍ[ℝ] := (Real.cos θ : ℍ[ℝ]) + Real.sin θ • μ

/-- For a unit pure quaternion `μ`, `μ² = −1`. -/
theorem mul_self_eq_neg_one_of_re_eq_zero {μ : ℍ[ℝ]} (hμ : μ.re = 0) (h1 : ‖μ‖ = 1) :
    μ * μ = -1 := by
  rw [← sq, Quaternion.sq_eq_neg_normSq.2 hμ, Quaternion.normSq_eq_norm_mul_self, h1]
  norm_num

/-- **`quatExp μ θ` is the quaternion exponential of `θμ`** for a unit pure quaternion `μ`. -/
theorem quatExp_eq_exp {μ : ℍ[ℝ]} (hμ : μ.re = 0) (h1 : ‖μ‖ = 1) (θ : ℝ) :
    quatExp μ θ = NormedSpace.exp (θ • μ) :=
  (exp_smul_imaginary θ hμ h1).symm

/-- `e^{iθ}` is `quatExp i θ`. -/
theorem quatExp_i (θ : ℝ) : quatExp ⟨0, 1, 0, 0⟩ θ = quatExpI θ := by
  rw [quatExpI_eq]; ext <;> simp [quatExp]

/-- `e^{jθ}` is `quatExp j θ`. -/
theorem quatExp_j (θ : ℝ) : quatExp ⟨0, 0, 1, 0⟩ θ = quatExpJ θ := by
  rw [quatExpJ_eq]; ext <;> simp [quatExp]

/-- **Ernst and Delsuc's quaternion Fourier transform** `∫∫ f(t) e^{iω₁t₁} e^{jω₂t₂} dt`. -/
def quatFourierErnst (f : ℝ × ℝ → ℍ[ℝ]) (ω : ℝ × ℝ) : ℍ[ℝ] :=
  ∫ t : ℝ × ℝ, f t * quatExpI (ω.1 * t.1) * quatExpJ (ω.2 * t.2)

/-- **Ell's two-sided quaternion Fourier transform** `∫∫ e^{iω₁t₁} f(t) e^{jω₂t₂} dt`. -/
def quatFourierEll (f : ℝ × ℝ → ℍ[ℝ]) (ω : ℝ × ℝ) : ℍ[ℝ] :=
  ∫ t : ℝ × ℝ, quatExpI (ω.1 * t.1) * f t * quatExpJ (ω.2 * t.2)

/-- **Sangwine and Ell's one-sided transform** `∫∫ e^{μ(ω₁t₁ + ω₂t₂)} f(t) dt`. -/
def quatFourierSangwineEll (μ : ℍ[ℝ]) (f : ℝ × ℝ → ℍ[ℝ]) (ω : ℝ × ℝ) : ℍ[ℝ] :=
  ∫ t : ℝ × ℝ, quatExp μ (ω.1 * t.1 + ω.2 * t.2) * f t

/-- **The quaternion Fourier transform of a one-dimensional signal** `∫ e^{μωt} f(t) dt`. -/
def quatFourierLine (μ : ℍ[ℝ]) (f : ℝ → ℍ[ℝ]) (ω : ℝ) : ℍ[ℝ] :=
  ∫ t : ℝ, quatExp μ (ω * t) * f t

/-- **The exponentials do not commute**: `e^{iπ/2} e^{jπ/2} = k ≠ −k = e^{jπ/2} e^{iπ/2}`, and
`e^{iπ/2}` does not commute with the signal value `j`. -/
theorem quatExpI_mul_quatExpJ_ne :
    quatExpI (π / 2) * quatExpJ (π / 2) ≠ quatExpJ (π / 2) * quatExpI (π / 2) ∧
      quatExpI (π / 2) * ⟨0, 0, 1, 0⟩ ≠ (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * quatExpI (π / 2) := by
  rw [quatExpI_eq, quatExpJ_eq, Real.cos_pi_div_two, Real.sin_pi_div_two]
  constructor <;> intro h <;> have := congrArg (fun q : ℍ[ℝ] => q.imK) h <;> norm_num at this

/-- **For complex signals the forms of Ernst and Ell agree**: `e^{iθ}` commutes with `ℂ ⊂ ℍ`. -/
theorem quatFourierErnst_ofComplex (g : ℝ × ℝ → ℂ) (ω : ℝ × ℝ) :
    quatFourierErnst (fun t => Quaternion.ofComplex (g t)) ω =
      quatFourierEll (fun t => Quaternion.ofComplex (g t)) ω := by
  unfold quatFourierErnst quatFourierEll
  congr 1; funext t
  rw [quatExpI, ← map_mul, mul_comm, map_mul]

/-- **Ell's form is Bülow and Sommer's** `F^q` at the frequency `−ω/(2π)`. -/
theorem quatFourierEll_eq_quatFourier (f : ℝ × ℝ → ℍ[ℝ]) (ω : ℝ × ℝ) :
    quatFourierEll f ω = quatFourier f (-ω.1 / (2 * π), -ω.2 / (2 * π)) := by
  unfold quatFourierEll quatFourier
  congr 1; funext t
  have hπ : (2 * π) ≠ 0 := by positivity
  congr 3 <;> field_simp

/-- **With `μ = i`, the transform of a complex signal is the classical one** `∫ e^{iωt} g(t) dt`. -/
theorem quatFourierLine_i_ofComplex {g : ℝ → ℂ} (hg : Integrable g) (ω : ℝ) :
    quatFourierLine ⟨0, 1, 0, 0⟩ (fun t => Quaternion.ofComplex (g t)) ω =
      Quaternion.ofComplex (∫ t, cexp ((ω * t : ℝ) * I) * g t) := by
  have hint : Integrable fun t => cexp ((ω * t : ℝ) * I) * g t := by
    refine hg.bdd_mul (c := 1) (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [← integral_ofComplex hint, quatFourierLine]
  congr 1; funext t
  rw [quatExp_i, quatExpI, map_mul]

/-- **Hitzer's split** `q₊ = ½(q + iqj)`. -/
def quatSplitPlus (q : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (q + ⟨0, 1, 0, 0⟩ * q * ⟨0, 0, 1, 0⟩)

/-- **Hitzer's split** `q₋ = ½(q − iqj)`. -/
def quatSplitMinus (q : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (q - ⟨0, 1, 0, 0⟩ * q * ⟨0, 0, 1, 0⟩)

/-- `q = q₊ + q₋`. -/
theorem quatSplit_add (q : ℍ[ℝ]) : quatSplitPlus q + quatSplitMinus q = q := by
  ext <;> simp [quatSplitPlus, quatSplitMinus] <;> ring

/-- `q₊ = ½(q₀ + q₃)(1 + k) + ½(q₁ − q₂)(i − j)`. -/
theorem quatSplitPlus_eq (q : ℍ[ℝ]) :
    quatSplitPlus q = ⟨(q.re + q.imK) / 2, (q.imI - q.imJ) / 2, (q.imJ - q.imI) / 2,
      (q.re + q.imK) / 2⟩ := by
  ext <;> simp [quatSplitPlus] <;> ring

/-- `q₋ = ½(q₀ − q₃)(1 − k) + ½(q₁ + q₂)(i + j)`. -/
theorem quatSplitMinus_eq (q : ℍ[ℝ]) :
    quatSplitMinus q = ⟨(q.re - q.imK) / 2, (q.imI + q.imJ) / 2, (q.imI + q.imJ) / 2,
      (q.imK - q.re) / 2⟩ := by
  ext <;> simp [quatSplitMinus] <;> ring

/-- `i q₊ j = q₊` and `i q₋ j = −q₋`. -/
theorem quatSplit_i_mul_mul_j (q : ℍ[ℝ]) :
    ⟨0, 1, 0, 0⟩ * quatSplitPlus q * ⟨0, 0, 1, 0⟩ = quatSplitPlus q ∧
      ⟨0, 1, 0, 0⟩ * quatSplitMinus q * ⟨0, 0, 1, 0⟩ = -quatSplitMinus q := by
  rw [quatSplitPlus_eq, quatSplitMinus_eq]
  constructor <;> ext <;> simp <;> ring

/-- **The split is orthogonal**: `⟨q₊, q₋⟩ = 0`, so `|q|² = |q₊|² + |q₋|²`. -/
theorem inner_quatSplitPlus_quatSplitMinus (q : ℍ[ℝ]) :
    inner ℝ (quatSplitPlus q) (quatSplitMinus q) = 0 ∧
      ‖q‖ ^ 2 = ‖quatSplitPlus q‖ ^ 2 + ‖quatSplitMinus q‖ ^ 2 := by
  have h0 : inner ℝ (quatSplitPlus q) (quatSplitMinus q) = 0 := by
    rw [Quaternion.inner_def, quatSplitPlus_eq, quatSplitMinus_eq]
    simp; ring
  refine ⟨h0, ?_⟩
  conv_lhs => rw [← quatSplit_add q]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right, h0, real_inner_comm (quatSplitPlus q) (quatSplitMinus q), h0]
  ring

end ClassicalAnalysis
