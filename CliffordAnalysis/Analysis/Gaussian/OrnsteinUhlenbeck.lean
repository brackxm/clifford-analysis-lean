/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.GaussianPoincare
public import CliffordAnalysis.Analysis.DiagonalFunctionalCalculus


/-!
# The Ornstein–Uhlenbeck semigroup and Mehler's formula

On `L²(γ)`, `γ` the standard Gaussian measure, with the Hermite polynomials `Heₖ` of
`Analysis/Gaussian/GaussianPoincare.lean`:

* `integral_mul_aeval_hermite_shift` — Gaussian integration by parts `∫ y g(y) dγ = ∫ g′ dγ` for
  `g(y) = Heₖ₊₁(u + b y)`;
* `integral_aeval_hermite_mul_add`, `integral_aeval_hermite_mehler` — **Mehler's formula on the
  Hermite polynomials**: `∫ Heₖ(a x + b y) dγ(y) = aᵏ Heₖ(x)` for `a² + b² = 1`, so
  `∫ Heₖ(e^{−t} x + √(1 − e^{−2t}) y) dγ(y) = e^{−kt} Heₖ(x)`, by `Heₖ₊₂ = X Heₖ₊₁ − (k + 1) Heₖ`
  (`hermite_succ_succ`);
* `hermiteGaussLine_isHilbertSum` — `L²(γ) = ⨁̂ₖ ℝ Heₖ`;
* `ornsteinUhlenbeckL2`, `isSelfAdjoint_ornsteinUhlenbeckL2` — **the Ornstein–Uhlenbeck operator**
  `L = −d²/dx² + x d/dx`, the self-adjoint diagonal operator with eigenvalue `k` on `ℝ Heₖ`, Hermite's
  equation (`derivative_derivative_hermite_sub`);
* `ornsteinUhlenbeckSemigroup`, `ornsteinUhlenbeckSemigroup_hermiteGaussLp` — `Pₜ = e^{−tL}` with
  `Pₜ Heₖ = e^{−kt} Heₖ`, and `ornsteinUhlenbeckSemigroup_hermiteGaussLp_eq_toLp` — **on `Heₖ`,
  `Pₜ` is Mehler's integral operator** `f ↦ ∫ f(e^{−t} · + √(1 − e^{−2t}) y) dγ(y)`;
* `norm_ornsteinUhlenbeckSemigroup_sub_le` — **exponential convergence to the mean**,
  `‖Pₜ f − P₀ f‖ ≤ e^{−t} ‖f‖`, `P₀` the projection onto the constants.
* `ornsteinUhlenbeckSemigroup_add`, `norm_ornsteinUhlenbeckSemigroup_le`,
  `integral_ornsteinUhlenbeckSemigroup` — `Pₛ Pₜ = Pₛ₊ₜ`, `‖Pₜ‖ ≤ 1`, and **the invariance of `γ`**,
  `∫ Pₜ f dγ = ∫ f dγ`;
* `norm_ornsteinUhlenbeckSemigroup_sub_le_norm_sub` — the decay of the variance,
  `‖Pₜ f − P₀ f‖ ≤ e^{−t} ‖f − P₀ f‖`.
* `starProjection_zero_ornsteinUhlenbeckSemigroup`, `abs_inner_ornsteinUhlenbeckSemigroup_sub_le` —
  **Gebelein's inequality** `|⟪F, Pₜ G⟫ − ⟪F, P₀ G⟫| ≤ e^{−t} ‖F − P₀ F‖ ‖G − P₀ G‖`: the maximal
  correlation of two standard Gaussians of correlation `e^{−t}` is `e^{−t}`.

Classical. That Mehler's integral operator is `Pₜ` on all of `L²(γ)`, not only on the polynomials,
is `Analysis/Gaussian/OrnsteinUhlenbeckKernel.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory
open scoped ENNReal NNReal

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- Real polynomials are integrable for `γ`. -/
theorem integrable_eval_gaussianReal (p : ℝ[X]) : Integrable (fun x : ℝ => p.eval x) γ := by
  simp_rw [eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_gaussianReal i).const_mul (p.coeff i)

theorem memLp_eval_gaussianReal (p : ℝ[X]) : MemLp (fun x : ℝ => p.eval x) 2 γ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrable_eval_gaussianReal (p ^ 2)).congr (ae_of_all _ fun x => ?_)
  simp

/-- `Heₖ₊₂ = X Heₖ₊₁ − (k + 1) Heₖ`. -/
theorem hermite_succ_succ (k : ℕ) :
    hermite (k + 2) = X * hermite (k + 1) - ((k + 1 : ℕ) : ℤ[X]) * hermite k := by
  rw [hermite_succ (k + 1), derivative_hermite_succ]

/-- `x ↦ Heₖ(a x₀ + b x)` as a real polynomial. -/
def hermiteShift (k : ℕ) (u b : ℝ) : ℝ[X] := ((hermite k).map (Int.castRingHom ℝ)).comp (C u + C b * X)

theorem eval_hermiteShift (k : ℕ) (u b y : ℝ) :
    (hermiteShift k u b).eval y = aeval (u + b * y) (hermite k) := by
  rw [hermiteShift, eval_comp, eval_map, aeval_def]
  simp [eval₂_eq_eval_map]

theorem hasDerivAt_aeval_hermite_shift (k : ℕ) (u b y : ℝ) :
    HasDerivAt (fun y => aeval (u + b * y) (hermite (k + 1)))
      (b * ((k + 1 : ℕ) * aeval (u + b * y) (hermite k))) y := by
  have h1 : HasDerivAt (fun y => u + b * y) b y := by
    simpa using ((hasDerivAt_id y).const_mul b).const_add u
  have h := ((hermite (k + 1)).hasDerivAt_aeval (u + b * y)).comp y h1
  rw [derivative_hermite_succ, map_mul, map_natCast] at h
  exact h.congr_deriv (by ring)

/-- **Gaussian integration by parts**: `∫ y g(y) dγ = ∫ g′ dγ`, here for
`g(y) = Heₖ₊₁(u + b y)`. -/
theorem integral_mul_aeval_hermite_shift (k : ℕ) (u b : ℝ) :
    ∫ y, y * aeval (u + b * y) (hermite (k + 1)) ∂γ =
      b * ((k + 1 : ℕ) * ∫ y, aeval (u + b * y) (hermite k) ∂γ) := by
  have hf : MemLp (fun y => aeval (u + b * y) (hermite (k + 1))) 2 γ := by
    simpa [eval_hermiteShift] using memLp_eval_gaussianReal (hermiteShift (k + 1) u b)
  have hf' : MemLp (fun y => b * ((k + 1 : ℕ) * aeval (u + b * y) (hermite k))) 2 γ := by
    refine ((memLp_eval_gaussianReal (hermiteShift k u b)).const_mul (b * (k + 1 : ℕ))).ae_eq
      (ae_of_all _ fun y => ?_)
    simp only [eval_hermiteShift]
    ring
  have h := integral_aeval_hermite_mul_deriv (hasDerivAt_aeval_hermite_shift k u b) hf hf' 0
  simp only [hermite_zero, map_one, one_mul, zero_add, hermite_one, aeval_X] at h
  rw [← h, integral_const_mul, integral_const_mul]

theorem integrable_aeval_hermite_shift (k : ℕ) (u b : ℝ) :
    Integrable (fun y => aeval (u + b * y) (hermite k)) γ := by
  simpa [eval_hermiteShift] using integrable_eval_gaussianReal (hermiteShift k u b)

theorem integrable_mul_aeval_hermite_shift (k : ℕ) (u b : ℝ) :
    Integrable (fun y => y * aeval (u + b * y) (hermite k)) γ := by
  exact (integrable_eval_gaussianReal (X * hermiteShift k u b)).congr
    (ae_of_all _ fun y => by simp [eval_hermiteShift])

/-- **Mehler's formula on the Hermite polynomials**: for `a² + b² = 1`,
`∫ Heₖ(a x + b y) dγ(y) = aᵏ Heₖ(x)`; by `Heₖ₊₂ = X Heₖ₊₁ − (k + 1) Heₖ` and Gaussian integration by
parts. -/
theorem integral_aeval_hermite_mul_add {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (x : ℝ) (k : ℕ) :
    ∫ y, aeval (a * x + b * y) (hermite k) ∂γ = a ^ k * aeval x (hermite k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp [hermite_zero]
    · have hy : Integrable (fun y : ℝ => y) γ :=
        (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
      simp only [zero_add, hermite_one, aeval_X, pow_one]
      rw [integral_add (integrable_const _) (hy.const_mul b), integral_const, integral_const_mul,
        integral_id_gaussianReal]
      simp
    · have e : ∀ y, aeval (a * x + b * y) (hermite (k + 2)) =
          (a * x) * aeval (a * x + b * y) (hermite (k + 1)) +
            b * (y * aeval (a * x + b * y) (hermite (k + 1))) -
            ((k + 1 : ℕ) : ℝ) * aeval (a * x + b * y) (hermite k) := fun y => by
        rw [hermite_succ_succ, map_sub, map_mul, map_mul, aeval_X, map_natCast]
        ring
      simp_rw [e]
      have i1 : Integrable (fun y => a * x * aeval (a * x + b * y) (hermite (k + 1))) γ :=
        (integrable_aeval_hermite_shift _ _ _).const_mul _
      have i2 : Integrable (fun y => b * (y * aeval (a * x + b * y) (hermite (k + 1)))) γ :=
        (integrable_mul_aeval_hermite_shift _ _ _).const_mul _
      have i3 : Integrable (fun y => ((k + 1 : ℕ) : ℝ) * aeval (a * x + b * y) (hermite k)) γ :=
        (integrable_aeval_hermite_shift _ _ _).const_mul _
      have i12 : Integrable (fun y => a * x * aeval (a * x + b * y) (hermite (k + 1)) +
          b * (y * aeval (a * x + b * y) (hermite (k + 1)))) γ := i1.add i2
      rw [integral_sub i12 i3, integral_add i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_mul_aeval_hermite_shift, ih (k + 1) (by omega), ih k (by omega),
        hermite_succ_succ, map_sub, map_mul, map_mul, aeval_X, map_natCast]
      have hb : b ^ 2 = 1 - a ^ 2 := by linarith
      linear_combination ((↑(k + 1 : ℕ) : ℝ) * a ^ k * aeval x (hermite k)) * hb

/-- **Mehler's formula for the Ornstein–Uhlenbeck semigroup on the Hermite polynomials**:
`∫ Heₖ(e^{−t} x + √(1 − e^{−2t}) y) dγ(y) = e^{−kt} Heₖ(x)` for `t ≥ 0`. -/
theorem integral_aeval_hermite_mehler {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (k : ℕ) :
    ∫ y, aeval (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) (hermite k) ∂γ =
      rexp (-(k * t)) * aeval x (hermite k) := by
  have h2 : rexp (-(2 * t)) = rexp (-t) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : rexp (-t) ^ 2 ≤ 1 := by
    rw [← h2]; exact Real.exp_le_one_iff.2 (by linarith)
  have hab : rexp (-t) ^ 2 + √(1 - rexp (-(2 * t))) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by rw [h2]; linarith), h2]; ring
  rw [integral_aeval_hermite_mul_add hab, ← Real.exp_nat_mul]
  congr 2; ring

/-! ## The Ornstein–Uhlenbeck operator on `L²(γ)` -/

theorem eq_zero_of_inner_hermiteGaussLp {F : Lp ℝ 2 γ} (h : ∀ k, inner ℝ (hermiteGaussLp k) F = 0) :
    F = 0 := by
  have hk : ∀ k, ∫ y, aeval y (hermite k) * (F : ℝ → ℝ) y ∂γ = 0 := fun k => by
    rw [← inner_hermiteGaussLp_toLp (Lp.memLp F), Lp.toLp_coeFn]
    exact h k
  exact Lp.ext ((ae_eq_zero_of_integral_aeval_hermite_mul_eq_zero (Lp.memLp F) hk).trans
    (Lp.coeFn_zero ℝ 2 γ).symm)

/-- The lines `ℝ Heₖ` of `L²(γ)`. -/
def hermiteGaussLine (k : ℕ) : Submodule ℝ (Lp ℝ 2 γ) := ℝ ∙ hermiteGaussLp k

instance (k : ℕ) : CompleteSpace (hermiteGaussLine k) := by
  unfold hermiteGaussLine; infer_instance

instance (k : ℕ) : (hermiteGaussLine k).HasOrthogonalProjection := by
  unfold hermiteGaussLine; infer_instance

theorem hermiteGaussLp_mem_hermiteGaussLine (k : ℕ) : hermiteGaussLp k ∈ hermiteGaussLine k :=
  Submodule.mem_span_singleton_self _

/-- **`L²(γ) = ⨁̂ₖ ℝ Heₖ`**. -/
theorem hermiteGaussLine_isHilbertSum :
    IsHilbertSum ℝ (fun k => hermiteGaussLine k) fun k => (hermiteGaussLine k).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.2 fun j k hjk => ?_) ?_
  · change hermiteGaussLine j ⟂ hermiteGaussLine k
    rw [hermiteGaussLine, hermiteGaussLine, Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    simp [inner_hermiteGaussLp, hjk]
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro F hF
    exact eq_zero_of_inner_hermiteGaussLp fun k => Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem k (hermiteGaussLp_mem_hermiteGaussLine k)) hF

/-- **The Ornstein–Uhlenbeck operator** `L = −d²/dx² + x d/dx` on `L²(γ)`, the diagonal operator
with eigenvalue `k` on `ℝ Heₖ` (Hermite's equation, `derivative_derivative_hermite_sub`). -/
def ornsteinUhlenbeckL2 : Lp ℝ 2 γ →ₗ.[ℝ] Lp ℝ 2 γ :=
  diagonalOperator hermiteGaussLine_isHilbertSum.OrthogonalFamily fun k => (k : ℝ)

/-- **The Ornstein–Uhlenbeck operator is self-adjoint.** -/
theorem isSelfAdjoint_ornsteinUhlenbeckL2 : IsSelfAdjoint ornsteinUhlenbeckL2 :=
  isSelfAdjoint_diagonalOperator (fun k : ℕ => (k : ℝ)) hermiteGaussLine_isHilbertSum

/-- The multiplier `λ ↦ e^{−t max(λ, 0)}`. -/
def ornsteinUhlenbeckMultiplier (t lam : ℝ) : ℝ := rexp (-(t * max lam 0))

theorem abs_ornsteinUhlenbeckMultiplier_le {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    |ornsteinUhlenbeckMultiplier t lam| ≤ 1 := by
  rw [ornsteinUhlenbeckMultiplier, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg ht (le_max_right _ _)

/-- **The Ornstein–Uhlenbeck semigroup** `Pₜ = e^{−tL}` on `L²(γ)`, `t ≥ 0`. -/
def ornsteinUhlenbeckSemigroup (t : ℝ) (f : Lp ℝ 2 γ) : Lp ℝ 2 γ :=
  diagonalCalc hermiteGaussLine (fun k : ℕ => (k : ℝ)) (ornsteinUhlenbeckMultiplier t) f

/-- `Pₜ Heₖ = e^{−kt} Heₖ`. -/
theorem ornsteinUhlenbeckSemigroup_hermiteGaussLp {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ornsteinUhlenbeckSemigroup t (hermiteGaussLp k) = rexp (-(k * t)) • hermiteGaussLp k := by
  refine eq_of_starProjection_eq hermiteGaussLine_isHilbertSum fun j => ?_
  rw [ornsteinUhlenbeckSemigroup, starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
    (abs_ornsteinUhlenbeckMultiplier_le ht), map_smul]
  by_cases hjk : j = k
  · subst hjk
    rw [Submodule.starProjection_eq_self_iff.2 (hermiteGaussLp_mem_hermiteGaussLine j),
      ornsteinUhlenbeckMultiplier, max_eq_left (Nat.cast_nonneg j), mul_comm]
  · rw [starProjection_eq_zero_of_mem hermiteGaussLine_isHilbertSum.OrthogonalFamily (Ne.symm hjk)
      (hermiteGaussLp_mem_hermiteGaussLine k), smul_zero, smul_zero]

theorem memLp_integral_aeval_hermite_mehler {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    MemLp (fun x => ∫ y, aeval (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) (hermite k) ∂γ) 2 γ :=
  ((memLp_aeval_gaussianReal (hermite k)).const_mul (rexp (-(k * t)))).ae_eq
    (ae_of_all _ fun x => (integral_aeval_hermite_mehler ht x k).symm)

/-- **Mehler's formula for `Pₜ`**: on `Heₖ` the semigroup is the integral operator
`Pₜ f(x) = ∫ f(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)`. -/
theorem ornsteinUhlenbeckSemigroup_hermiteGaussLp_eq_toLp {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ornsteinUhlenbeckSemigroup t (hermiteGaussLp k) =
      (memLp_integral_aeval_hermite_mehler ht k).toLp _ := by
  rw [ornsteinUhlenbeckSemigroup_hermiteGaussLp ht]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (rexp (-(k * t))) (hermiteGaussLp k),
    (memLp_aeval_gaussianReal (hermite k)).coeFn_toLp,
    (memLp_integral_aeval_hermite_mehler ht k).coeFn_toLp] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, hermiteGaussLp, h2, smul_eq_mul, integral_aeval_hermite_mehler ht]

/-- **Exponential convergence to the mean**: `‖Pₜ f − P₀ f‖ ≤ e^{−t} ‖f‖`, `P₀ f = (∫ f dγ) · 1` the
projection onto the constants — the spectral gap `1` of `L`, the Poincaré constant of
`Analysis/Gaussian/GaussianPoincare.lean`. -/
theorem norm_ornsteinUhlenbeckSemigroup_sub_le {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    ‖ornsteinUhlenbeckSemigroup t f - (hermiteGaussLine 0).starProjection f‖ ≤ rexp (-t) * ‖f‖ := by
  set ψ : ℝ → ℝ := fun lam => if lam ≤ 0 then 0 else rexp (-(t * max lam 1))
  have hψ : ∀ lam, |ψ lam| ≤ rexp (-t) := fun lam => by
    simp only [ψ]; split_ifs
    · simpa using (Real.exp_pos _).le
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
      exact le_mul_of_one_le_right ht (le_max_right _ _)
  have heq : ornsteinUhlenbeckSemigroup t f - (hermiteGaussLine 0).starProjection f =
      diagonalCalc hermiteGaussLine (fun k : ℕ => (k : ℝ)) ψ f :=
    eq_of_starProjection_eq hermiteGaussLine_isHilbertSum fun j => by
      rw [map_sub, ornsteinUhlenbeckSemigroup, starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
        (abs_ornsteinUhlenbeckMultiplier_le ht), starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
        hψ, ornsteinUhlenbeckMultiplier]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
        simp [ψ]
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        rw [starProjection_eq_zero_of_mem hermiteGaussLine_isHilbertSum.OrthogonalFamily
          (Nat.pos_iff_ne_zero.1 hj).symm (Submodule.starProjection_apply_mem _ _), sub_zero]
        simp only [ψ, ite_eq_right (show ¬ (j : ℝ) ≤ 0 by linarith), max_eq_left hj1,
          max_eq_left (show (0 : ℝ) ≤ j by linarith)]
  rw [heq]
  exact norm_diagonalCalc_le hermiteGaussLine_isHilbertSum _ hψ f

/-! ## Properties of the semigroup -/

/-- **The semigroup law** `Pₛ Pₜ = Pₛ₊ₜ`. -/
theorem ornsteinUhlenbeckSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    ornsteinUhlenbeckSemigroup s (ornsteinUhlenbeckSemigroup t f) =
      ornsteinUhlenbeckSemigroup (s + t) f := by
  rw [ornsteinUhlenbeckSemigroup, ornsteinUhlenbeckSemigroup, ornsteinUhlenbeckSemigroup,
    ← diagonalCalc_mul hermiteGaussLine_isHilbertSum _ (abs_ornsteinUhlenbeckMultiplier_le hs)
      (abs_ornsteinUhlenbeckMultiplier_le ht)]
  congr 1
  funext lam
  rw [ornsteinUhlenbeckMultiplier, ornsteinUhlenbeckMultiplier, ornsteinUhlenbeckMultiplier,
    ← Real.exp_add]
  congr 1; ring

/-- **`Pₜ` is a contraction** of `L²(γ)`. -/
theorem norm_ornsteinUhlenbeckSemigroup_le {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    ‖ornsteinUhlenbeckSemigroup t f‖ ≤ ‖f‖ := by
  have h := norm_diagonalCalc_le hermiteGaussLine_isHilbertSum (fun k : ℕ => (k : ℝ))
    (abs_ornsteinUhlenbeckMultiplier_le ht) f
  rw [one_mul] at h
  exact h

/-- `Pₜ` fixes the constants: `Pₜ P₀ f = P₀ f`. -/
theorem ornsteinUhlenbeckSemigroup_starProjection_zero {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    ornsteinUhlenbeckSemigroup t ((hermiteGaussLine 0).starProjection f) =
      (hermiteGaussLine 0).starProjection f := by
  refine eq_of_starProjection_eq hermiteGaussLine_isHilbertSum fun j => ?_
  rw [ornsteinUhlenbeckSemigroup, starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
    (abs_ornsteinUhlenbeckMultiplier_le ht)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [ornsteinUhlenbeckMultiplier]
  · rw [starProjection_eq_zero_of_mem hermiteGaussLine_isHilbertSum.OrthogonalFamily
      (Nat.pos_iff_ne_zero.1 hj).symm (Submodule.starProjection_apply_mem _ _), smul_zero]

/-- **The decay of the variance**: `‖Pₜ f − P₀ f‖ ≤ e^{−t} ‖f − P₀ f‖`, so
`Var_γ(Pₜ f) ≤ e^{−2t} Var_γ(f)`. -/
theorem norm_ornsteinUhlenbeckSemigroup_sub_le_norm_sub {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    ‖ornsteinUhlenbeckSemigroup t f - (hermiteGaussLine 0).starProjection f‖ ≤
      rexp (-t) * ‖f - (hermiteGaussLine 0).starProjection f‖ := by
  have h := norm_ornsteinUhlenbeckSemigroup_sub_le ht (f - (hermiteGaussLine 0).starProjection f)
  have hlin : ornsteinUhlenbeckSemigroup t (f - (hermiteGaussLine 0).starProjection f) =
      ornsteinUhlenbeckSemigroup t f - (hermiteGaussLine 0).starProjection f := by
    have hsub : ∀ g, ornsteinUhlenbeckSemigroup t (f - g) =
        ornsteinUhlenbeckSemigroup t f - ornsteinUhlenbeckSemigroup t g := fun g =>
      eq_of_starProjection_eq hermiteGaussLine_isHilbertSum fun j => by
        simp only [ornsteinUhlenbeckSemigroup, map_sub,
          starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
            (abs_ornsteinUhlenbeckMultiplier_le ht), smul_sub]
    rw [hsub, ornsteinUhlenbeckSemigroup_starProjection_zero ht f]
  rw [hlin, map_sub, Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _),
    sub_self, sub_zero] at h
  exact h

/-- **`γ` is invariant**: `∫ Pₜ f dγ = ∫ f dγ`, `Pₜ` being symmetric and fixing `He₀ = 1`. -/
theorem integral_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    ∫ x, (ornsteinUhlenbeckSemigroup t f : ℝ → ℝ) x ∂γ = ∫ x, (f : ℝ → ℝ) x ∂γ := by
  have h0 : ∀ g : Lp ℝ 2 γ, inner ℝ (hermiteGaussLp 0) g = ∫ x, (g : ℝ → ℝ) x ∂γ := fun g => by
    rw [← Lp.toLp_coeFn g (Lp.memLp g), inner_hermiteGaussLp_toLp]
    simp [hermite_zero]
  rw [← h0, ← h0, ornsteinUhlenbeckSemigroup, ← inner_diagonalCalc_left hermiteGaussLine_isHilbertSum _
    (abs_ornsteinUhlenbeckMultiplier_le ht), ← ornsteinUhlenbeckSemigroup,
    ornsteinUhlenbeckSemigroup_hermiteGaussLp ht]
  simp

/-- `Pₜ` preserves the mean: `P₀ Pₜ G = P₀ G`, `P₀` the projection onto the constants. -/
theorem starProjection_zero_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 ≤ t) (G : Lp ℝ 2 γ) :
    (hermiteGaussLine 0).starProjection (ornsteinUhlenbeckSemigroup t G) =
      (hermiteGaussLine 0).starProjection G := by
  rw [ornsteinUhlenbeckSemigroup, starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
    (abs_ornsteinUhlenbeckMultiplier_le ht)]
  simp [ornsteinUhlenbeckMultiplier]

/-- **Gebelein's inequality**: the maximal correlation of two standard Gaussians of correlation
`e^{−t}` is `e^{−t}`; in `L²(γ)`, `|⟪F, Pₜ G⟫ − ⟪F, P₀ G⟫| ≤ e^{−t} ‖F − P₀ F‖ ‖G − P₀ G‖`, the left
side being the covariance of `F(X)` and `G(Y)`. -/
theorem abs_inner_ornsteinUhlenbeckSemigroup_sub_le {t : ℝ} (ht : 0 ≤ t) (F G : Lp ℝ 2 γ) :
    |inner ℝ F (ornsteinUhlenbeckSemigroup t G) - inner ℝ F ((hermiteGaussLine 0).starProjection G)| ≤
      rexp (-t) * ‖F - (hermiteGaussLine 0).starProjection F‖ *
        ‖G - (hermiteGaussLine 0).starProjection G‖ := by
  have hQw : (hermiteGaussLine 0).starProjection
      (ornsteinUhlenbeckSemigroup t G - (hermiteGaussLine 0).starProjection G) = 0 := by
    rw [map_sub, starProjection_zero_ornsteinUhlenbeckSemigroup ht,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _), sub_self]
  have h1 : inner ℝ F (ornsteinUhlenbeckSemigroup t G) -
      inner ℝ F ((hermiteGaussLine 0).starProjection G) =
      inner ℝ (F - (hermiteGaussLine 0).starProjection F)
        (ornsteinUhlenbeckSemigroup t G - (hermiteGaussLine 0).starProjection G) := by
    rw [inner_sub_left, ← inner_sub_right, Submodule.inner_starProjection_left_eq_right, hQw,
      inner_zero_right, sub_zero]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h2 := norm_ornsteinUhlenbeckSemigroup_sub_le_norm_sub ht G
  calc ‖F - (hermiteGaussLine 0).starProjection F‖ *
        ‖ornsteinUhlenbeckSemigroup t G - (hermiteGaussLine 0).starProjection G‖ ≤
        ‖F - (hermiteGaussLine 0).starProjection F‖ *
          (rexp (-t) * ‖G - (hermiteGaussLine 0).starProjection G‖) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := by ring

end CliffordAnalysis
