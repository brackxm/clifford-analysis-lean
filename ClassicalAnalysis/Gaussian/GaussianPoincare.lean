/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HermiteGaussian


/-!
# The Hermite basis of `L²(γ)` and the Gaussian Poincaré inequality

For the standard Gaussian measure `γ` (mathlib's `gaussianReal 0 1`) and mathlib's probabilists'
Hermite polynomials `Heₖ`:

* `integrable_aeval_gaussianReal`, `memLp_aeval_gaussianReal` — polynomials lie in `L¹(γ)` and
  `L²(γ)`, from the finiteness of the Gaussian moments;
* `hermiteGaussHilbertBasis` — **the `Heₖ/√k!` are a Hilbert basis of `L²(γ)`**: orthonormal and
  complete by `ClassicalAnalysis/Gaussian/HermiteGaussian.lean`;
* `hasSum_integral_aeval_hermite_mul_sq` — **Parseval**, `∫ F² dγ = ∑ₖ (∫ Heₖ F dγ)²/k!`;
* `integral_aeval_hermite_mul_deriv` — **integration by parts against `γ`**,
  `∫ Heₖ f′ dγ = ∫ Heₖ₊₁ f dγ` for `f`, `f′ ∈ L²(γ)`, from `(Heₖ e^{−x²/2})′ = −Heₖ₊₁ e^{−x²/2}`;
* `integral_sq_sub_sq_integral_le_integral_deriv_sq` — **the Gaussian Poincaré inequality**
  `Var_γ(f) = ∫ f² dγ − (∫ f dγ)² ≤ ∫ f′² dγ` for differentiable `f` with `f`, `f′ ∈ L²(γ)`: with
  `aₖ = ∫ Heₖ f dγ`, `Var_γ(f) = ∑_{k≥1} aₖ²/k!` while `∫ f′² dγ = ∑_{k≥1} aₖ²/(k − 1)!`.

* `integral_sq_sub_sq_integral_affine`, `integral_sq_sub_sq_integral_eq_iff` — **the constant is
  sharp**, and equality holds exactly for the affine `f = a + b x`: equality forces the Hermite
  coefficients `aₖ`, `k ≥ 2`, to vanish.
* `integral_aeval_hermite_mul_eq_integral_iterate`, `hasSum_integral_iterate_sq`,
  `integral_deriv_sq_sub_le_variance` — **Stroock's formula** `∫ Heₙ f dγ = ∫ f⁽ⁿ⁾ dγ` for `f` with
  all derivatives in `L²(γ)`, so `∫ f² dγ = ∑ₙ (∫ f⁽ⁿ⁾ dγ)²/n!`, and **the second-order Poincaré
  inequality** `Var_γ(f) ≥ ∫ f′² dγ − ½ ∫ f″² dγ` (Houdré–Kagan).
* `sum_range_neg_one_pow_mul_choose_succ`, `hasSum_ite_le_iff`,
  `zero_le_neg_one_pow_mul_variance_sub_sum` — **the Houdré–Kagan inequalities**:
  `(−1)ᵐ (Var_γ(f) − ∑_{k=1}^m (−1)^{k+1}/k! ∫ (f⁽ᵏ⁾)² dγ) ≥ 0` for every `m`, the chaos coefficients
  being the partial alternating binomial sums `∑_{k ≤ m} (−1)ᵏ C(N, k) = (−1)ᵐ C(N − 1, m)`.
* `integral_mul_integral_le_integral_mul` — **Chebyshev's association inequality**: monotone `f`, `g`
  are positively correlated, `∫ f dμ ∫ g dμ ≤ ∫ f g dμ`, for every probability measure `μ` on `ℝ`.
* `sq_integral_deriv_le_variance` — **Cacoullos's lower bound** `Var_γ(f) ≥ (∫ f′ dγ)²`.
* `integrable_of_abs_le`, `sq_integral_le_integral_sq`, `variance_prod_le` — **the Efron–Stein
  inequality** for two factors: `Var_{μ⊗ν}(f) ≤ ∫ Var_μ(f(·, y)) dν(y) + ∫ Var_ν(f(x, ·)) dμ(x)` for
  probability measures `μ`, `ν` and bounded measurable `f`.
* `variance_prod_gaussianReal_le` — **the Gaussian Poincaré inequality on `ℝ²`**, by tensorization:
  `Var_{γ⊗γ}(f) ≤ ∫ (f₁² + f₂²) d(γ ⊗ γ)` for bounded `f` with bounded measurable partial derivatives.

Classical. The constant `1` is the spectral gap of the Ornstein–Uhlenbeck operator, whose
eigenfunctions are the `Heₖ` (Hermite's equation, `derivative_derivative_hermite_sub`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace ClassicalAnalysis

local notation "γ" => gaussianReal 0 1

theorem integrable_pow_gaussianReal (i : ℕ) : Integrable (fun x : ℝ => x ^ i) γ := by
  have h : MemLp (id : ℝ → ℝ) (i : ℝ≥0∞) γ := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) (i : NNReal)
  refine h.integrable_norm_pow'.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

/-- Polynomials are integrable for the standard Gaussian measure. -/
theorem integrable_aeval_gaussianReal (p : ℤ[X]) : Integrable (fun x : ℝ => aeval x p) γ := by
  simp_rw [aeval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ => by
    simpa [zsmul_eq_mul] using (integrable_pow_gaussianReal i).const_mul (p.coeff i : ℝ)

theorem memLp_aeval_gaussianReal (p : ℤ[X]) : MemLp (fun x : ℝ => aeval x p) 2 γ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrable_aeval_gaussianReal (p ^ 2)).congr (ae_of_all _ fun x => ?_)
  simp

/-- `Heₖ` as a class in `L²(γ)`. -/
def hermiteGaussLp (k : ℕ) : Lp ℝ 2 γ := (memLp_aeval_gaussianReal (hermite k)).toLp _

theorem inner_hermiteGaussLp_toLp {F : ℝ → ℝ} (hF : MemLp F 2 γ) (k : ℕ) :
    inner ℝ (hermiteGaussLp k) (hF.toLp F) = ∫ x, aeval x (hermite k) * F x ∂γ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_aeval_gaussianReal (hermite k)).coeFn_toLp, hF.coeFn_toLp] with x h1 h2
  change inner ℝ (((memLp_aeval_gaussianReal (hermite k)).toLp _ : ℝ → ℝ) x) ((hF.toLp F : ℝ → ℝ) x) = _
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

theorem inner_hermiteGaussLp (j k : ℕ) :
    inner ℝ (hermiteGaussLp j) (hermiteGaussLp k) = if j = k then (k.factorial : ℝ) else 0 := by
  rw [show hermiteGaussLp k = (memLp_aeval_gaussianReal (hermite k)).toLp _ from rfl,
    inner_hermiteGaussLp_toLp]
  exact integral_aeval_hermite_mul_aeval_hermite_gaussianReal j k

/-- The normalized `Heₖ/√k!`. -/
def normalizedHermiteGaussLp (k : ℕ) : Lp ℝ 2 γ := (√(k.factorial : ℝ))⁻¹ • hermiteGaussLp k

theorem orthonormal_normalizedHermiteGaussLp : Orthonormal ℝ normalizedHermiteGaussLp := by
  rw [orthonormal_iff_ite]
  intro j k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [normalizedHermiteGaussLp, normalizedHermiteGaussLp, real_inner_smul_left, real_inner_smul_right,
    inner_hermiteGaussLp]
  split_ifs with h
  · subst h
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hk.le, inv_mul_cancel₀ hk.ne']
  · simp

/-- **The Hermite polynomials are a Hilbert basis of `L²(γ)`**: the `Heₖ/√k!`, orthonormal by
`integral_aeval_hermite_mul_aeval_hermite_gaussianReal`, complete by
`ae_eq_zero_of_integral_aeval_hermite_mul_eq_zero`. -/
def hermiteGaussHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 γ) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_normalizedHermiteGaussLp <| by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hk : ∀ k, ∫ y, aeval y (hermite k) * (x : ℝ → ℝ) y ∂γ = 0 := fun k => by
      have h := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self k)) hx
      rw [normalizedHermiteGaussLp, real_inner_smul_left, mul_eq_zero] at h
      have hne : (√(k.factorial : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast k.factorial_pos)).ne'
      have h' := h.resolve_left hne
      rw [← inner_hermiteGaussLp_toLp (Lp.memLp x), Lp.toLp_coeFn]
      exact h'
    have h0 := ae_eq_zero_of_integral_aeval_hermite_mul_eq_zero (Lp.memLp x) hk
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 γ).symm)

@[simp] theorem coe_hermiteGaussHilbertBasis :
    ⇑hermiteGaussHilbertBasis = normalizedHermiteGaussLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **Parseval in `L²(γ)`**: `∫ F² dγ = ∑ₖ (∫ Heₖ F dγ)²/k!` for `F ∈ L²(γ)`. -/
theorem hasSum_integral_aeval_hermite_mul_sq {F : ℝ → ℝ} (hF : MemLp F 2 γ) :
    HasSum (fun k => (∫ x, aeval x (hermite k) * F x ∂γ) ^ 2 / k.factorial) (∫ x, F x ^ 2 ∂γ) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (hermiteGaussHilbertBasis.repr (hF.toLp F))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  have hn : ‖hF.toLp F‖ ^ 2 = ∫ x, F x ^ 2 ∂γ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    change inner ℝ ((hF.toLp F : ℝ → ℝ) x) ((hF.toLp F : ℝ → ℝ) x) = _
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
    simp [sq]
  rw [hn] at h
  refine h.congr_fun fun k => ?_
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [HilbertBasis.repr_apply_apply, coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp,
    real_inner_smul_left, inner_hermiteGaussLp_toLp, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt hk.le, div_eq_inv_mul]

theorem integrable_gaussianPDFReal_mul {g : ℝ → ℝ} (hg : Integrable g γ) :
    Integrable (fun x => gaussianPDFReal 0 1 x * g x) volume := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]

theorem hasDerivAt_gaussianPDFReal_mul_aeval_hermite (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x => gaussianPDFReal 0 1 x * aeval x (hermite k))
      (-(gaussianPDFReal 0 1 x * aeval x (hermite (k + 1)))) x := by
  have hp : HasDerivAt (fun x => gaussianPDFReal 0 1 x) (-(x * gaussianPDFReal 0 1 x)) x := by
    simp_rw [gaussianPDFReal_zero_one]
    have h := ((((hasDerivAt_id x).pow 2).neg).div_const 2).exp.const_mul (√(2 * π))⁻¹
    convert h using 1
    · funext y; simp [Pi.neg_apply, Pi.pow_apply]
    · simp [Pi.neg_apply, Pi.pow_apply]; ring
  convert hp.mul ((hermite k).hasDerivAt_aeval x) using 1
  rw [hermite_succ, map_sub, map_mul, aeval_X]
  ring

/-- **Integration by parts against the Gaussian**: `∫ Heₖ f′ dγ = ∫ Heₖ₊₁ f dγ` for `f`, `f′ ∈ L²(γ)`,
from `(Heₖ e^{−x²/2})′ = −Heₖ₊₁ e^{−x²/2}`. -/
theorem integral_aeval_hermite_mul_deriv {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : MemLp f 2 γ) (hf' : MemLp f' 2 γ) (k : ℕ) :
    ∫ x, aeval x (hermite k) * f' x ∂γ = ∫ x, aeval x (hermite (k + 1)) * f x ∂γ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have i1 : Integrable (fun x => gaussianPDFReal 0 1 x * (aeval x (hermite (k + 1)) * f x)) volume :=
    integrable_gaussianPDFReal_mul ((memLp_aeval_gaussianReal _).integrable_mul hf)
  have i2 : Integrable (fun x => gaussianPDFReal 0 1 x * (aeval x (hermite k) * f' x)) volume :=
    integrable_gaussianPDFReal_mul ((memLp_aeval_gaussianReal _).integrable_mul hf')
  have i3 : Integrable (fun x => gaussianPDFReal 0 1 x * (aeval x (hermite k) * f x)) volume :=
    integrable_gaussianPDFReal_mul ((memLp_aeval_gaussianReal _).integrable_mul hf)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (u' := f')
    (v := fun x => gaussianPDFReal 0 1 x * aeval x (hermite k))
    (v' := fun x => -(gaussianPDFReal 0 1 x * aeval x (hermite (k + 1))))
    (fun x _ => hd x) (fun x _ => hasDerivAt_gaussianPDFReal_mul_aeval_hermite k x)
    (i1.neg.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply, Pi.neg_apply]; ring))
    (i2.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
    (i3.congr (ae_of_all _ fun x => by simp only [Pi.mul_apply]; ring))
  have e1 : ∫ x, f x * -(gaussianPDFReal 0 1 x * aeval x (hermite (k + 1))) =
      -∫ x, gaussianPDFReal 0 1 x • (aeval x (hermite (k + 1)) * f x) := by
    rw [← integral_neg]; congr 1; funext x; rw [smul_eq_mul]; ring
  have e2 : ∫ x, f' x * (gaussianPDFReal 0 1 x * aeval x (hermite k)) =
      ∫ x, gaussianPDFReal 0 1 x • (aeval x (hermite k) * f' x) := by
    congr 1; funext x; rw [smul_eq_mul]; ring
  rw [e1, e2, neg_inj] at h
  exact h.symm

/-- **The Gaussian Poincaré inequality**: `Var_γ(f) = ∫ f² dγ − (∫ f dγ)² ≤ ∫ f′² dγ` for `f`
differentiable with `f`, `f′ ∈ L²(γ)`: with `aₖ = ∫ Heₖ f dγ`, `Var_γ(f) = ∑_{k≥1} aₖ²/k!` and
`∫ f′² dγ = ∑_{k≥1} aₖ²/(k − 1)!`. -/
theorem integral_sq_sub_sq_integral_le_integral_deriv_sq {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf : MemLp f 2 γ) (hf' : MemLp f' 2 γ) :
    ∫ x, f x ^ 2 ∂γ - (∫ x, f x ∂γ) ^ 2 ≤ ∫ x, f' x ^ 2 ∂γ := by
  set a : ℕ → ℝ := fun k => ∫ x, aeval x (hermite k) * f x ∂γ
  have hP := hasSum_integral_aeval_hermite_mul_sq hf
  have hP' := hasSum_integral_aeval_hermite_mul_sq hf'
  simp_rw [integral_aeval_hermite_mul_deriv hd hf hf'] at hP'
  have ha0 : a 0 = ∫ x, f x ∂γ := by simp [a, hermite_zero]
  have hshift := (hasSum_nat_add_iff' 1).2 hP
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one]
    at hshift
  change HasSum _ (∫ x, f x ^ 2 ∂γ - a 0 ^ 2) at hshift
  rw [ha0] at hshift
  refine hasSum_le (fun k => ?_) hshift hP'
  have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  exact div_le_div_of_nonneg_left (sq_nonneg _) h1 h2

/-- **The Gaussian Poincaré inequality is sharp**: for `f(x) = a + b x`,
`∫ f² dγ − (∫ f dγ)² = b² = ∫ f′² dγ`. -/
theorem integral_sq_sub_sq_integral_affine (a b : ℝ) :
    ∫ x, (a + b * x) ^ 2 ∂γ - (∫ x, (a + b * x) ∂γ) ^ 2 = ∫ _x, b ^ 2 ∂γ := by
  have h2 : ∫ x, x * x ∂γ = 1 := by
    simpa [hermite_one] using integral_aeval_hermite_mul_aeval_hermite_gaussianReal 1 1
  have h1 : ∫ x, x ∂γ = 0 := integral_id_gaussianReal
  have hx : Integrable (fun x : ℝ => x) γ := by simpa using integrable_pow_gaussianReal 1
  have hxx : Integrable (fun x : ℝ => x * x) γ := by
    simpa [sq] using integrable_pow_gaussianReal 2
  have e : ∀ x : ℝ, (a + b * x) ^ 2 = a ^ 2 + (2 * a * b) * x + b ^ 2 * (x * x) := fun x => by ring
  simp_rw [e]
  have i1 : Integrable (fun x : ℝ => a ^ 2 + 2 * a * b * x) γ :=
    (integrable_const _).add (hx.const_mul _)
  have i2 : Integrable (fun x : ℝ => b ^ 2 * (x * x)) γ := hxx.const_mul _
  have i3 : Integrable (fun x : ℝ => 2 * a * b * x) γ := hx.const_mul _
  have i4 : Integrable (fun x : ℝ => b * x) γ := hx.const_mul _
  rw [integral_add i1 i2, integral_add (integrable_const _) i3, integral_add (integrable_const _) i4,
    integral_const_mul, integral_const_mul, integral_const_mul, h1, h2]
  simp

/-- **The equality case of the Gaussian Poincaré inequality**: for `f` differentiable with `f`,
`f′ ∈ L²(γ)`, `Var_γ(f) = ∫ f′² dγ` iff `f` is affine. -/
theorem integral_sq_sub_sq_integral_eq_iff {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : MemLp f 2 γ) (hf' : MemLp f' 2 γ) :
    ∫ x, f x ^ 2 ∂γ - (∫ x, f x ∂γ) ^ 2 = ∫ x, f' x ^ 2 ∂γ ↔ ∃ a b : ℝ, ∀ x, f x = a + b * x := by
  constructor
  · intro heq
    set a : ℕ → ℝ := fun k => ∫ x, aeval x (hermite k) * f x ∂γ
    have hP := hasSum_integral_aeval_hermite_mul_sq hf
    have hP' := hasSum_integral_aeval_hermite_mul_sq hf'
    simp_rw [integral_aeval_hermite_mul_deriv hd hf hf'] at hP'
    have ha0 : a 0 = ∫ x, f x ∂γ := by simp [a, hermite_zero]
    have hshift := (hasSum_nat_add_iff' 1).2 hP
    simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one]
      at hshift
    change HasSum _ (∫ x, f x ^ 2 ∂γ - a 0 ^ 2) at hshift
    rw [ha0, heq] at hshift
    have hle : ∀ k : ℕ, a (k + 1) ^ 2 / ((k + 1).factorial : ℝ) ≤ a (k + 1) ^ 2 / k.factorial := fun k => by
      have h1 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
      exact div_le_div_of_nonneg_left (sq_nonneg _) h1 h2
    have hzero : ∀ j, 2 ≤ j → a j = 0 := fun j hj => by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 + 1 := ⟨j - 2, by omega⟩
      by_contra hne
      have hlt : a (k + 1 + 1) ^ 2 / ((k + 1 + 1).factorial : ℝ) <
          a (k + 1 + 1) ^ 2 / (k + 1).factorial := by
        have h1 : (0 : ℝ) < (k + 1).factorial := by exact_mod_cast (k + 1).factorial_pos
        have h2 : ((k + 1).factorial : ℝ) < (k + 1 + 1).factorial := by
          rw [Nat.factorial_succ (k + 1)]; push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact div_lt_div_of_pos_left (by positivity) h1 h2
      exact (hasSum_lt hle hlt hshift hP').false
    -- `f = a₀ + a₁ x` almost everywhere
    have hx : MemLp (fun x : ℝ => x) 2 γ := by
      have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
      norm_num at this
      exact this
    have hlin : MemLp (fun x : ℝ => a 0 + a 1 * x) 2 γ := (memLp_const _).add (hx.const_mul _)
    have hmem : MemLp (fun x => f x - (a 0 + a 1 * x)) 2 γ := hf.sub hlin
    have hk : ∀ k, ∫ x, aeval x (hermite k) * (f x - (a 0 + a 1 * x)) ∂γ = 0 := fun k => by
      have i1 : Integrable (fun x => aeval x (hermite k) * f x) γ :=
        (memLp_aeval_gaussianReal _).integrable_mul hf
      have i2 : Integrable (fun x => aeval x (hermite k) * aeval x (hermite 0)) γ :=
        (memLp_aeval_gaussianReal _).integrable_mul (memLp_aeval_gaussianReal _)
      have i3 : Integrable (fun x => aeval x (hermite k) * aeval x (hermite 1)) γ :=
        (memLp_aeval_gaussianReal _).integrable_mul (memLp_aeval_gaussianReal _)
      have e : ∀ x, aeval x (hermite k) * (f x - (a 0 + a 1 * x)) =
          aeval x (hermite k) * f x - (a 0 * (aeval x (hermite k) * aeval x (hermite 0)) +
            a 1 * (aeval x (hermite k) * aeval x (hermite 1))) := fun x => by
        simp [hermite_zero]; ring
      simp_rw [e]
      have i23 : Integrable (fun x => a 0 * (aeval x (hermite k) * aeval x (hermite 0)) +
          a 1 * (aeval x (hermite k) * aeval x (hermite 1))) γ := (i2.const_mul _).add (i3.const_mul _)
      rw [integral_sub i1 i23, integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul,
        integral_const_mul, integral_aeval_hermite_mul_aeval_hermite_gaussianReal,
        integral_aeval_hermite_mul_aeval_hermite_gaussianReal]
      change a k - _ = 0
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [hzero (k + 2) (by omega)]; simp
    have hae := ae_eq_zero_of_integral_aeval_hermite_mul_eq_zero hmem hk
    have hae' : f =ᵐ[volume] fun x => a 0 + a 1 * x :=
      (hae.filter_mono (gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal))).ae_le).mono
        fun x hx => by
        simpa [sub_eq_zero] using hx
    have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
    refine ⟨a 0, a 1, fun x => congrFun ((Continuous.ae_eq_iff_eq volume hfc (by fun_prop)).1 hae') x⟩
  · rintro ⟨a, b, hab⟩
    have hf'b : ∀ x, f' x = b := fun x => by
      have h := ((hasDerivAt_id x).const_mul b).const_add a
      rw [show (fun y => a + b * id y) = f from funext fun y => (hab y).symm] at h
      simpa using (hd x).unique h
    simp_rw [hab, hf'b]
    exact integral_sq_sub_sq_integral_affine a b

/-- **Stroock's formula**: for `F₀` with successive derivatives `Fₖ₊₁ = Fₖ′`, all in `L²(γ)`,
`∫ Heₙ Fₖ dγ = ∫ Fₖ₊ₙ dγ`; the Hermite coefficients of `F₀` are the means of its derivatives. -/
theorem integral_aeval_hermite_mul_eq_integral_iterate {F : ℕ → ℝ → ℝ}
    (hd : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) (hm : ∀ k, MemLp (F k) 2 γ) (k n : ℕ) :
    ∫ x, aeval x (hermite n) * F k x ∂γ = ∫ x, F (k + n) x ∂γ := by
  induction n generalizing k with
  | zero => simp [hermite_zero]
  | succ n ih =>
    rw [← integral_aeval_hermite_mul_deriv (hd k) (hm k) (hm (k + 1)) n, ih (k + 1)]
    rw [Nat.add_right_comm k 1 n, Nat.add_assoc]

/-- **The chaos expansion of the norm**: `∫ Fₖ² dγ = ∑ₙ (∫ Fₖ₊ₙ dγ)²/n!`. -/
theorem hasSum_integral_iterate_sq {F : ℕ → ℝ → ℝ}
    (hd : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) (hm : ∀ k, MemLp (F k) 2 γ) (k : ℕ) :
    HasSum (fun n => (∫ x, F (k + n) x ∂γ) ^ 2 / n !) (∫ x, F k x ^ 2 ∂γ) := by
  have h := hasSum_integral_aeval_hermite_mul_sq (hm k)
  simp_rw [integral_aeval_hermite_mul_eq_integral_iterate hd hm k] at h
  exact h

/-- **The second-order Poincaré inequality** (Houdré–Kagan): `Var_γ(f) ≥ ∫ f′² dγ − ½ ∫ f″² dγ`,
for `f` with all derivatives in `L²(γ)`; the chaos coefficient is `(n − 1)(n − 2)/(2 n!) ≥ 0`. -/
theorem integral_deriv_sq_sub_le_variance {F : ℕ → ℝ → ℝ}
    (hd : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) (hm : ∀ k, MemLp (F k) 2 γ) :
    ∫ x, F 1 x ^ 2 ∂γ - 1 / 2 * ∫ x, F 2 x ^ 2 ∂γ ≤
      ∫ x, F 0 x ^ 2 ∂γ - (∫ x, F 0 x ∂γ) ^ 2 := by
  set a : ℕ → ℝ := fun n => ∫ x, F n x ∂γ
  have h0 := hasSum_integral_iterate_sq hd hm 0
  have h1 := hasSum_integral_iterate_sq hd hm 1
  have h2 := hasSum_integral_iterate_sq hd hm 2
  simp only [zero_add] at h0
  -- shift: `∫ F₀² − a₀² = ∑_m a_{m+1}²/(m+1)!`, and the `m = 0` terms
  have h0' := (hasSum_nat_add_iff' 2).2 h0
  have h1' := (hasSum_nat_add_iff' 1).2 h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one] at h0' h1'
  -- termwise: `a_{j+2}²/(j+2)! − a_{j+2}²/(j+1)! + ½ a_{j+2}²/j! ≥ 0`
  have hcomb := (h0'.sub h1').add (h2.mul_left (1 / 2))
  have hterm : ∀ j : ℕ, 0 ≤ (∫ x, F (j + 2) x ∂γ) ^ 2 / ((j + 2) ! : ℝ) -
      (∫ x, F (1 + (j + 1)) x ∂γ) ^ 2 / ((j + 1) ! : ℝ) +
      1 / 2 * ((∫ x, F (2 + j) x ∂γ) ^ 2 / (j ! : ℝ)) := fun j => by
    rw [show 1 + (j + 1) = j + 2 by ring, show 2 + j = j + 2 by ring]
    have f1 : ((j + 2) ! : ℝ) = (j + 2) * (j + 1) * j ! := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have f2 : ((j + 1) ! : ℝ) = (j + 1) * j ! := by rw [Nat.factorial_succ]; push_cast; ring
    have hj : (0 : ℝ) < j ! := by positivity
    rw [f1, f2]
    have e : (∫ x, F (j + 2) x ∂γ) ^ 2 / ((j + 2) * (j + 1) * j !) -
        (∫ x, F (j + 2) x ∂γ) ^ 2 / ((j + 1) * j !) +
        1 / 2 * ((∫ x, F (j + 2) x ∂γ) ^ 2 / j !) =
        (∫ x, F (j + 2) x ∂γ) ^ 2 * ((j + 1) * j) / (2 * ((j + 2) * (j + 1) * j !)) := by
      field_simp; ring
    rw [e]; positivity
  have hnn := hasSum_le (fun j => hterm j) hasSum_zero hcomb
  simp only [Nat.add_zero] at hnn
  linarith

/-- The partial alternating sums of the binomial coefficients:
`∑_{k ≤ m} (−1)ᵏ C(N + 1, k) = (−1)ᵐ C(N, m)`. -/
theorem sum_range_neg_one_pow_mul_choose_succ (N m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((N + 1).choose k : ℝ) =
      (-1) ^ m * (N.choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast; ring

/-- A sum shifted by `k` with zeros in front. -/
theorem hasSum_ite_le_iff {g : ℕ → ℝ} {s : ℝ} (k : ℕ) :
    HasSum (fun N => if k ≤ N then g (N - k) else 0) s ↔ HasSum g s := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, (if k ≤ i then g (i - k) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [Finset.mem_range] at hi; simp [show ¬ k ≤ i by omega]
  rw [h0, sub_zero]
  simp

/-- **The Houdré–Kagan inequalities**: for `f` with all derivatives in `L²(γ)` and every `m`,
`(−1)ᵐ (Var_γ(f) − ∑_{k=1}^m (−1)^{k+1}/k! ∫ (f⁽ᵏ⁾)² dγ) ≥ 0`; `m = 1` is the Poincaré inequality.
In the chaos expansion the coefficient of `(∫ f⁽ᴺ⁾ dγ)²/N!` is `C(N − 1, m) ≥ 0`, by the partial
alternating sums of the binomial coefficients. -/
theorem zero_le_neg_one_pow_mul_variance_sub_sum {F : ℕ → ℝ → ℝ}
    (hd : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x) (hm : ∀ k, MemLp (F k) 2 γ) (m : ℕ) :
    0 ≤ (-1) ^ m * (∫ x, F 0 x ^ 2 ∂γ - (∫ x, F 0 x ∂γ) ^ 2 -
      ∑ k ∈ Finset.range m, (-1) ^ k / ((k + 1) ! : ℝ) * ∫ x, F (k + 1) x ^ 2 ∂γ) := by
  have hT : ∀ k, HasSum (fun N => if k ≤ N then (∫ x, F (k + (N - k)) x ∂γ) ^ 2 / ((N - k) ! : ℝ)
      else 0) (∫ x, F k x ^ 2 ∂γ) := fun k =>
    (hasSum_ite_le_iff (g := fun n => (∫ x, F (k + n) x ∂γ) ^ 2 / (n ! : ℝ)) k).2
      (hasSum_integral_iterate_sq hd hm k)
  have hsum := (hT 0).sub (hasSum_sum (s := Finset.range m) fun k _ => (hT (k + 1)).mul_left
    ((-1) ^ k / ((k + 1) ! : ℝ)))
  set u : ℕ → ℝ := fun N => (∫ x, F N x ∂γ) ^ 2 / (N ! : ℝ) *
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (N.choose k : ℝ)
  have hu : ∀ N : ℕ, (if 0 ≤ N then (∫ x, F (0 + (N - 0)) x ∂γ) ^ 2 / ((N - 0) ! : ℝ) else 0) -
      ∑ k ∈ Finset.range m, (-1) ^ k / ((k + 1) ! : ℝ) *
        (if k + 1 ≤ N then (∫ x, F (k + 1 + (N - (k + 1))) x ∂γ) ^ 2 / ((N - (k + 1)) ! : ℝ)
          else 0) = u N := fun N => by
    simp only [u, zero_le, ite_true, zero_add, Nat.sub_zero]
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k + 1 ≤ N
    · simp only [hk, ↓reduceIte]
      rw [show k + 1 + (N - (k + 1)) = N by omega]
      have c := Nat.choose_mul_factorial_mul_factorial hk
      have h1 : ((k + 1) ! : ℝ) ≠ 0 := by positivity
      have h2 : ((N - (k + 1)) ! : ℝ) ≠ 0 := by positivity
      have h3 : (N ! : ℝ) ≠ 0 := by positivity
      have h4 : (N.choose (k + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
      rw [← c]
      push_cast
      field_simp
      ring
    · simp only [hk, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : N < k + 1)]
      simp
  simp_rw [hu] at hsum
  -- `u 0 = a₀²` and `u (N + 1) = a²/(N+1)! (−1)ᵐ C(N, m)`
  have hu0 : u 0 = (∫ x, F 0 x ∂γ) ^ 2 := by
    simp only [u, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]
    simp
  have hshift := (hasSum_nat_add_iff' 1).2 hsum
  simp only [Finset.sum_range_one, hu0] at hshift
  have hnn : ∀ N : ℕ, 0 ≤ (-1) ^ m * u (N + 1) := fun N => by
    simp only [u]
    rw [sum_range_neg_one_pow_mul_choose_succ]
    have : (-1 : ℝ) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [show (-1 : ℝ) ^ m * ((∫ x, F (N + 1) x ∂γ) ^ 2 / ((N + 1) ! : ℝ) * ((-1) ^ m * (N.choose m : ℝ)))
        = ((-1) ^ m * (-1) ^ m) * ((∫ x, F (N + 1) x ∂γ) ^ 2 / ((N + 1) ! : ℝ) * (N.choose m : ℝ)) by
        ring, this, one_mul]
    positivity
  have := hasSum_le (fun N => hnn N) hasSum_zero (hshift.mul_left ((-1) ^ m))
  convert this using 2
  ring

/-- **Chebyshev's association inequality**: for a probability measure `μ` on `ℝ` and monotone
`f`, `g` in `L²(μ)`, `∫ f dμ ∫ g dμ ≤ ∫ f g dμ`; `(f(x) − f(y))(g(x) − g(y)) ≥ 0` integrates over
`μ ⊗ μ` to `2 Cov_μ(f, g)`. -/
theorem integral_mul_integral_le_integral_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have hfi : Integrable f μ := hf2.integrable one_le_two
  have hgi : Integrable g μ := hg2.integrable one_le_two
  have hfg : Integrable (fun x => f x * g x) μ := hf2.integrable_mul hg2
  have hnn : 0 ≤ ∫ q, (f q.1 - f q.2) * (g q.1 - g q.2) ∂(μ.prod μ) :=
    integral_nonneg fun q => by
      rcases le_total q.1 q.2 with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf h)) (sub_nonpos.2 (hg h))
      · exact mul_nonneg (sub_nonneg.2 (hf h)) (sub_nonneg.2 (hg h))
  have e : ∀ q : ℝ × ℝ, (f q.1 - f q.2) * (g q.1 - g q.2) =
      f q.1 * g q.1 + f q.2 * g q.2 - (f q.1 * g q.2 + f q.2 * g q.1) := fun q => by ring
  simp_rw [e] at hnn
  have i1 : Integrable (fun q : ℝ × ℝ => f q.1 * g q.1) (μ.prod μ) :=
    hfg.comp_fst μ
  have i2 : Integrable (fun q : ℝ × ℝ => f q.2 * g q.2) (μ.prod μ) :=
    hfg.comp_snd μ
  have i3 : Integrable (fun q : ℝ × ℝ => f q.1 * g q.2) (μ.prod μ) := hfi.mul_prod hgi
  have i4 : Integrable (fun q : ℝ × ℝ => f q.2 * g q.1) (μ.prod μ) := by
    have := hgi.mul_prod hfi
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only; ring
  have i12 : Integrable (fun q : ℝ × ℝ => f q.1 * g q.1 + f q.2 * g q.2) (μ.prod μ) := i1.add i2
  have i34 : Integrable (fun q : ℝ × ℝ => f q.1 * g q.2 + f q.2 * g q.1) (μ.prod μ) := i3.add i4
  rw [integral_sub i12 i34, integral_add i1 i2, integral_add i3 i4,
    integral_fun_fst (fun x => f x * g x), integral_fun_snd (fun x => f x * g x),
    integral_prod_mul (fun x => f x) (fun x => g x)] at hnn
  have h4 : ∫ q : ℝ × ℝ, f q.2 * g q.1 ∂(μ.prod μ) = (∫ x, g x ∂μ) * ∫ x, f x ∂μ := by
    rw [← integral_prod_mul (fun x => g x) (fun x => f x)]
    congr 1; funext q; ring
  rw [h4] at hnn
  have hu : μ.real Set.univ = 1 := by simp
  rw [hu, one_smul] at hnn
  nlinarith

/-- **Cacoullos's lower bound**: `Var_γ(f) ≥ (∫ f′ dγ)²` for differentiable `f` with `f`,
`f′ ∈ L²(γ)`; `Var_γ(f) = ∑_{k ≥ 1} aₖ²/k!` and `a₁ = ∫ x f dγ = ∫ f′ dγ`. -/
theorem sq_integral_deriv_le_variance {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : MemLp f 2 γ) (hf' : MemLp f' 2 γ) :
    (∫ x, f' x ∂γ) ^ 2 ≤ ∫ x, f x ^ 2 ∂γ - (∫ x, f x ∂γ) ^ 2 := by
  have hP := hasSum_integral_aeval_hermite_mul_sq hf
  have hshift := (hasSum_nat_add_iff' 1).2 hP
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
    hermite_zero, map_one, one_mul] at hshift
  have h1 : ∫ x, aeval x (hermite 1) * f x ∂γ = ∫ x, f' x ∂γ := by
    rw [← integral_aeval_hermite_mul_deriv hd hf hf' 0]; simp [hermite_zero]
  have hle := le_hasSum hshift 0 fun k _ => by positivity
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, div_one, h1] at hle
  exact hle

/-- A bounded measurable function is integrable for a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- **Jensen for the square**: `(∫ g dμ)² ≤ ∫ g² dμ` for a probability measure and bounded
measurable `g`. -/
theorem sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ
  have hi : Integrable g μ := integrable_of_abs_le hg hC
  have hi2 : Integrable (fun x => g x ^ 2) μ := integrable_of_abs_le (hg.pow_const 2)
    (C := C ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have h0 : 0 ≤ ∫ x, (g x - c) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : ∀ x, (g x - c) ^ 2 = g x ^ 2 - 2 * c * g x + c ^ 2 := fun x => by ring
  simp_rw [e] at h0
  have i1 : Integrable (fun x => g x ^ 2 - 2 * c * g x) μ := hi2.sub (hi.const_mul _)
  rw [integral_add i1 (integrable_const _), integral_sub hi2 (hi.const_mul _), integral_const_mul,
    integral_const] at h0
  have hu : μ.real Set.univ = 1 := by simp
  rw [hu, one_smul] at h0
  nlinarith

/-- **The Efron–Stein inequality for two factors**: for probability measures `μ`, `ν` and bounded
measurable `f` on `α × β`, the variance of `f` under `μ ⊗ ν` is at most the sum of the averaged
variances of its sections:
`Var(f) ≤ ∫ Var_μ(f(·, y)) dν(y) + ∫ Var_ν(f(x, ·)) dμ(x)`. -/
theorem variance_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α × β → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C) :
    ∫ q, f q ^ 2 ∂(μ.prod ν) - (∫ q, f q ∂(μ.prod ν)) ^ 2 ≤
      ∫ y, (∫ x, f (x, y) ^ 2 ∂μ - (∫ x, f (x, y) ∂μ) ^ 2) ∂ν +
        ∫ x, (∫ y, f (x, y) ^ 2 ∂ν - (∫ y, f (x, y) ∂ν) ^ 2) ∂μ := by
  set m : β → ℝ := fun y => ∫ x, f (x, y) ∂μ
  set n : α → ℝ := fun x => ∫ y, f (x, y) ∂ν
  set M := ∫ q, f q ∂(μ.prod ν)
  have hf2 : ∀ q, |f q ^ 2| ≤ C ^ 2 := fun q => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC q) 2
  have hfi : Integrable f (μ.prod ν) := integrable_of_abs_le hf hC
  have hfi2 : Integrable (fun q => f q ^ 2) (μ.prod ν) := integrable_of_abs_le (hf.pow_const 2) hf2
  have hmm : Measurable m := (hf.stronglyMeasurable.integral_prod_left').measurable
  have hnm : Measurable n := (hf.stronglyMeasurable.integral_prod_right').measurable
  have hmC : ∀ y, |m y| ≤ C := fun y => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f (x, y))
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _)
    simpa using this
  have hnC : ∀ x, |n x| ≤ C := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => f (x, y))
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC _)
    simpa using this
  -- the sections
  have hsx : ∀ y, Integrable (fun x => f (x, y)) μ := fun y =>
    integrable_of_abs_le (hf.comp (measurable_id.prodMk measurable_const)) fun x => hC _
  have hsy : ∀ x, Integrable (fun y => f (x, y)) ν := fun x =>
    integrable_of_abs_le (hf.comp (measurable_const.prodMk measurable_id)) fun y => hC _
  have hsx2 : ∀ y, Integrable (fun x => f (x, y) ^ 2) μ := fun y =>
    integrable_of_abs_le ((hf.comp (measurable_id.prodMk measurable_const)).pow_const 2)
      fun x => hf2 _
  have hsy2 : ∀ x, Integrable (fun y => f (x, y) ^ 2) ν := fun x =>
    integrable_of_abs_le ((hf.comp (measurable_const.prodMk measurable_id)).pow_const 2)
      fun y => hf2 _
  have hmi : Integrable m ν := integrable_of_abs_le hmm hmC
  have hni : Integrable n μ := integrable_of_abs_le hnm hnC
  have hm2 : Integrable (fun y => m y ^ 2) ν := integrable_of_abs_le (hmm.pow_const 2)
    (C := C ^ 2) fun y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmC y) 2
  have hn2 : Integrable (fun x => n x ^ 2) μ := integrable_of_abs_le (hnm.pow_const 2)
    (C := C ^ 2) fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hnC x) 2
  -- the iterated integrals
  have hMn : ∫ x, n x ∂μ = M := (integral_prod f hfi).symm
  have hMm : ∫ y, m y ∂ν = M := (integral_prod_symm f hfi).symm
  have hF2x : ∫ x, ∫ y, f (x, y) ^ 2 ∂ν ∂μ = ∫ q, f q ^ 2 ∂(μ.prod ν) :=
    (integral_prod _ hfi2).symm
  have hF2y : ∫ y, ∫ x, f (x, y) ^ 2 ∂μ ∂ν = ∫ q, f q ^ 2 ∂(μ.prod ν) :=
    (integral_prod_symm _ hfi2).symm
  -- Jensen in `x` for `f(x, y) − n(x)`, then integrate in `y`
  have hg : Integrable (fun q : α × β => (f q - n q.1) ^ 2) (μ.prod ν) :=
    integrable_of_abs_le ((hf.sub (hnm.comp measurable_fst)).pow_const 2) (C := (2 * C) ^ 2)
      fun q => by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |f q - n q.1| ≤ |f q| + |n q.1| := abs_sub _ _
          _ ≤ 2 * C := by linarith [hC q, hnC q.1]
  have hJ : ∀ y, (m y - M) ^ 2 ≤ ∫ x, (f (x, y) - n x) ^ 2 ∂μ := fun y => by
    have h := sq_integral_le_integral_sq (μ := μ) (g := fun x => f (x, y) - n x)
      ((hf.comp (measurable_id.prodMk measurable_const)).sub hnm) (C := 2 * C) fun x => by
        calc |f (x, y) - n x| ≤ |f (x, y)| + |n x| := abs_sub _ _
          _ ≤ 2 * C := by linarith [hC (x, y), hnC x]
    rwa [integral_sub (hsx y) hni, hMn] at h
  have hMC : |M| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := m)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hmC y)
    rw [hMm] at this
    simpa using this
  have hmMi : Integrable (fun y => (m y - M) ^ 2) ν :=
    integrable_of_abs_le ((hmm.sub measurable_const).pow_const 2) (C := (2 * C) ^ 2) fun y => by
      rw [abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      calc |m y - M| ≤ |m y| + |M| := abs_sub _ _
        _ ≤ 2 * C := by linarith [hmC y]
  have hJi : ∫ y, (m y - M) ^ 2 ∂ν ≤ ∫ q, (f q - n q.1) ^ 2 ∂(μ.prod ν) := by
    rw [integral_prod_symm _ hg]
    exact integral_mono hmMi hg.integral_prod_right hJ
  -- evaluate both sides
  have hL : ∫ y, (m y - M) ^ 2 ∂ν = ∫ y, m y ^ 2 ∂ν - M ^ 2 := by
    have e : ∀ y, (m y - M) ^ 2 = m y ^ 2 - 2 * M * m y + M ^ 2 := fun y => by ring
    simp_rw [e]
    have i1 : Integrable (fun y => m y ^ 2 - 2 * M * m y) ν := hm2.sub (hmi.const_mul _)
    rw [integral_add i1 (integrable_const _),
      integral_sub hm2 (hmi.const_mul _), integral_const_mul, hMm, integral_const]
    simp; ring
  have hfn : ∫ q, f q * n q.1 ∂(μ.prod ν) = ∫ x, n x ^ 2 ∂μ := by
    have hi : Integrable (fun q : α × β => f q * n q.1) (μ.prod ν) :=
      integrable_of_abs_le (hf.mul (hnm.comp measurable_fst)) (C := C * C) fun q => by
        rw [abs_mul]; exact mul_le_mul (hC q) (hnC q.1) (abs_nonneg _) ((abs_nonneg _).trans (hC q))
    rw [integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [integral_mul_const, sq]
  have hnn : ∫ q, n q.1 ^ 2 ∂(μ.prod ν) = ∫ x, n x ^ 2 ∂μ := by
    have hi : Integrable (fun q : α × β => n q.1 ^ 2) (μ.prod ν) :=
      integrable_of_abs_le ((hnm.comp measurable_fst).pow_const 2) (C := C ^ 2) fun q => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hnC q.1) 2
    rw [integral_prod _ hi]
    simp
  have hR : ∫ q, (f q - n q.1) ^ 2 ∂(μ.prod ν) = ∫ q, f q ^ 2 ∂(μ.prod ν) - ∫ x, n x ^ 2 ∂μ := by
    have e : ∀ q : α × β, (f q - n q.1) ^ 2 = f q ^ 2 - 2 * (f q * n q.1) + n q.1 ^ 2 :=
      fun q => by ring
    simp_rw [e]
    have i1 : Integrable (fun q : α × β => f q * n q.1) (μ.prod ν) :=
      integrable_of_abs_le (hf.mul (hnm.comp measurable_fst)) (C := C * C) fun q => by
        rw [abs_mul]; exact mul_le_mul (hC q) (hnC q.1) (abs_nonneg _) ((abs_nonneg _).trans (hC q))
    have i2 : Integrable (fun q : α × β => n q.1 ^ 2) (μ.prod ν) :=
      integrable_of_abs_le ((hnm.comp measurable_fst).pow_const 2) (C := C ^ 2) fun q => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hnC q.1) 2
    have i3 : Integrable (fun q : α × β => f q ^ 2 - 2 * (f q * n q.1)) (μ.prod ν) :=
      hfi2.sub (i1.const_mul _)
    rw [integral_add i3 i2, integral_sub hfi2 (i1.const_mul _),
      integral_const_mul, hfn, hnn]
    ring
  -- the right-hand side
  have hRHS1 : ∫ y, (∫ x, f (x, y) ^ 2 ∂μ - m y ^ 2) ∂ν =
      ∫ q, f q ^ 2 ∂(μ.prod ν) - ∫ y, m y ^ 2 ∂ν := by
    rw [integral_sub hfi2.integral_prod_right hm2, hF2y]
  have hRHS2 : ∫ x, (∫ y, f (x, y) ^ 2 ∂ν - n x ^ 2) ∂μ =
      ∫ q, f q ^ 2 ∂(μ.prod ν) - ∫ x, n x ^ 2 ∂μ := by
    rw [integral_sub hfi2.integral_prod_left hn2, hF2x]
  change _ ≤ ∫ y, (∫ x, f (x, y) ^ 2 ∂μ - m y ^ 2) ∂ν + ∫ x, (∫ y, f (x, y) ^ 2 ∂ν - n x ^ 2) ∂μ
  rw [hRHS1, hRHS2]
  linarith

/-- **The Gaussian Poincaré inequality on `ℝ²`**, by tensorization: for bounded measurable `f` on
`ℝ × ℝ` with bounded measurable partial derivatives `f₁`, `f₂`,
`Var_{γ ⊗ γ}(f) ≤ ∫ (f₁² + f₂²) d(γ ⊗ γ)`, from Efron–Stein and the Poincaré inequality on each
section. -/
theorem variance_prod_gaussianReal_le {f f₁ f₂ : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {C : ℝ} (hC : ∀ q, |f q| ≤ C)
    (hC₁ : ∀ q, |f₁ q| ≤ C) (hC₂ : ∀ q, |f₂ q| ≤ C)
    (hd₁ : ∀ x y, HasDerivAt (fun x => f (x, y)) (f₁ (x, y)) x)
    (hd₂ : ∀ x y, HasDerivAt (fun y => f (x, y)) (f₂ (x, y)) y) :
    ∫ q, f q ^ 2 ∂((γ).prod γ) - (∫ q, f q ∂((γ).prod γ)) ^ 2 ≤
      ∫ q, (f₁ q ^ 2 + f₂ q ^ 2) ∂((γ).prod γ) := by
  have hsq : ∀ {g : ℝ × ℝ → ℝ}, Measurable g → (∀ q, |g q| ≤ C) →
      Integrable (fun q => g q ^ 2) ((γ).prod γ) := fun {g} hg hgC =>
    integrable_of_abs_le (hg.pow_const 2) (C := C ^ 2) fun q => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgC q) 2
  have hmemLp : ∀ {g : ℝ → ℝ}, Measurable g → (∀ x, |g x| ≤ C) → MemLp g 2 γ := fun {g} hg hgC =>
    MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hgC x)
  refine (variance_prod_le hf hC).trans ?_
  have h1 : ∫ y, (∫ x, f (x, y) ^ 2 ∂γ - (∫ x, f (x, y) ∂γ) ^ 2) ∂γ ≤ ∫ q, f₁ q ^ 2 ∂((γ).prod γ) := by
    rw [integral_prod_symm _ (hsq hf₁ hC₁)]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_)
      (hsq hf₁ hC₁).integral_prod_right (ae_of_all _ fun y => ?_)
    · exact sub_nonneg.2 (sq_integral_le_integral_sq
        (hf.comp (measurable_id.prodMk measurable_const)) fun x => hC _)
    · exact integral_sq_sub_sq_integral_le_integral_deriv_sq (fun x => hd₁ x y)
        (hmemLp (hf.comp (measurable_id.prodMk measurable_const)) fun x => hC _)
        (hmemLp (hf₁.comp (measurable_id.prodMk measurable_const)) fun x => hC₁ _)
  have h2 : ∫ x, (∫ y, f (x, y) ^ 2 ∂γ - (∫ y, f (x, y) ∂γ) ^ 2) ∂γ ≤ ∫ q, f₂ q ^ 2 ∂((γ).prod γ) := by
    rw [integral_prod _ (hsq hf₂ hC₂)]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
      (hsq hf₂ hC₂).integral_prod_left (ae_of_all _ fun x => ?_)
    · exact sub_nonneg.2 (sq_integral_le_integral_sq
        (hf.comp (measurable_const.prodMk measurable_id)) fun y => hC _)
    · exact integral_sq_sub_sq_integral_le_integral_deriv_sq (fun y => hd₂ x y)
        (hmemLp (hf.comp (measurable_const.prodMk measurable_id)) fun y => hC _)
        (hmemLp (hf₂.comp (measurable_const.prodMk measurable_id)) fun y => hC₂ _)
  rw [integral_add (hsq hf₁ hC₁) (hsq hf₂ hC₂)]
  linarith

end ClassicalAnalysis
