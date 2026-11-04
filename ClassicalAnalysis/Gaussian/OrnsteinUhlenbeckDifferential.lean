/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.OrnsteinUhlenbeck


/-!
# The Ornstein–Uhlenbeck operator is `−d²/dx² + x d/dx`

The operator `L` of `ClassicalAnalysis/Gaussian/OrnsteinUhlenbeck.lean` is defined spectrally, by the eigenvalue `k`
on `ℝ Heₖ`. On twice differentiable functions it is the differential operator:

* `mul_aeval_hermite_succ` — `x Heₖ₊₁ = Heₖ₊₂ + (k + 1) Heₖ`;
* `integral_aeval_hermite_mul_ornsteinUhlenbeck` — `∫ Heₖ (−f″ + x f′) dγ = k ∫ Heₖ f dγ`, by the
  Gaussian integration by parts `∫ Heₖ g′ dγ = ∫ Heₖ₊₁ g dγ` of `ClassicalAnalysis/Gaussian/GaussianPoincare.lean`;
* `mem_graph_ornsteinUhlenbeckL2` — **`L f = −f″ + x f′`**: for `f`, `f′`, `f″` and `x f′` in
  `L²(γ)`, `f` lies in the domain of `L`;
* `inner_ornsteinUhlenbeck_toLp` — **the Dirichlet form** `⟪L f, f⟫ = ∫ f′² dγ`;
* `hasSum_inner_ornsteinUhlenbeckSemigroup_right`, `hasSum_integral_exp_inner_ornsteinUhlenbeckSemigroup`
  — `⟪F, Pₜ G⟫ = ∑ₖ e^{−kt} ⟪F, eₖ⟫ ⟪eₖ, G⟫`, and its integral against `e^{−t} dt`;
* `integral_mul_sub_mul_integral_eq` — **the covariance identity**
  `Cov_γ(f, g) = ∫_0^∞ e^{−t} ∫ f′ Pₜ g′ dγ dt`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory Set

namespace ClassicalAnalysis

local notation "γ" => gaussianReal 0 1

/-- `X Heₖ = Heₖ₊₁ + k Heₖ₋₁`, read at `x`, for `k ≥ 1`. -/
theorem mul_aeval_hermite_succ (k : ℕ) (x : ℝ) :
    x * aeval x (hermite (k + 1)) = aeval x (hermite (k + 2)) + (k + 1) * aeval x (hermite k) := by
  rw [hermite_succ_succ]
  simp only [map_sub, map_mul, aeval_X, map_natCast]
  push_cast; ring

/-- **The coefficients of `−f″ + x f′`**: `∫ Heₖ (−f″ + x f′) dγ = k ∫ Heₖ f dγ`, for `f`, `f′`,
`f″` and `x f′` in `L²(γ)`. -/
theorem integral_aeval_hermite_mul_ornsteinUhlenbeck {f f₁ f₂ : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f₁ x) x) (hd₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hf : MemLp f 2 γ)
    (hf₁ : MemLp f₁ 2 γ) (hf₂ : MemLp f₂ 2 γ) (hx : MemLp (fun x => x * f₁ x) 2 γ) (k : ℕ) :
    ∫ x, aeval x (hermite k) * (-f₂ x + x * f₁ x) ∂γ = k * ∫ x, aeval x (hermite k) * f x ∂γ := by
  have ibp := integral_aeval_hermite_mul_deriv hd hf hf₁
  have ibp₁ := integral_aeval_hermite_mul_deriv hd₁ hf₁ hf₂
  have i2 : Integrable (fun x => aeval x (hermite k) * f₂ x) γ :=
    (memLp_aeval_gaussianReal _).integrable_mul hf₂
  have i3 : Integrable (fun x => aeval x (hermite k) * (x * f₁ x)) γ :=
    (memLp_aeval_gaussianReal _).integrable_mul hx
  have e : ∀ x, aeval x (hermite k) * (-f₂ x + x * f₁ x) =
      -(aeval x (hermite k) * f₂ x) + aeval x (hermite k) * (x * f₁ x) := fun x => by ring
  have i2' : Integrable (fun x => -(aeval x (hermite k) * f₂ x)) γ := i2.neg
  simp_rw [e]
  rw [integral_add i2' i3, integral_neg, ibp₁, ibp]
  rcases k with _ | k
  · have e0 : ∀ x, aeval x (hermite 0) * (x * f₁ x) = aeval x (hermite 1) * f₁ x := fun x => by
      simp
    simp_rw [e0]
    rw [ibp]; simp
  · have i4 : Integrable (fun x => aeval x (hermite (k + 2)) * f₁ x) γ :=
      (memLp_aeval_gaussianReal _).integrable_mul hf₁
    have i5 : Integrable (fun x => aeval x (hermite k) * f₁ x) γ :=
      (memLp_aeval_gaussianReal _).integrable_mul hf₁
    have e1 : ∀ x, aeval x (hermite (k + 1)) * (x * f₁ x) =
        aeval x (hermite (k + 2)) * f₁ x + (k + 1) * (aeval x (hermite k) * f₁ x) := fun x => by
      rw [← mul_assoc, mul_comm (aeval x _) x, mul_aeval_hermite_succ]; ring
    simp_rw [e1]
    rw [integral_add i4 (i5.const_mul _), integral_const_mul, ibp, ibp]
    push_cast; ring

/-- **The Ornstein–Uhlenbeck operator is `−d²/dx² + x d/dx`**: for `f` twice differentiable with
`f`, `f′`, `f″` and `x f′` in `L²(γ)`, `f` lies in the domain of `L` and `L f = −f″ + x f′`. -/
theorem mem_graph_ornsteinUhlenbeckL2 {f f₁ f₂ : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f₁ x) x) (hd₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hf : MemLp f 2 γ)
    (hf₁ : MemLp f₁ 2 γ) (hf₂ : MemLp f₂ 2 γ) (hx : MemLp (fun x => x * f₁ x) 2 γ) :
    (hf.toLp f, (hf₂.neg.add hx).toLp (fun x => -f₂ x + x * f₁ x)) ∈ ornsteinUhlenbeckL2.graph := by
  have hg : MemLp (fun x => -f₂ x + x * f₁ x) 2 γ := hf₂.neg.add hx
  have hproj : ∀ k : ℕ, (hermiteGaussLine k).starProjection (hg.toLp _) =
      (k : ℝ) • (hermiteGaussLine k).starProjection (hf.toLp f) := fun k => by
    change (ℝ ∙ hermiteGaussLp k).starProjection _ = (k : ℝ) • (ℝ ∙ hermiteGaussLp k).starProjection _
    rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton, smul_smul,
      inner_hermiteGaussLp_toLp, inner_hermiteGaussLp_toLp,
      integral_aeval_hermite_mul_ornsteinUhlenbeck hd hd₁ hf hf₁ hf₂ hx, mul_div_assoc]
  refine (mem_graph_diagonalOperator_iff _ hermiteGaussLine_isHilbertSum).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteGaussLine_isHilbertSum
    (hg.toLp _)).summable.congr fun k => by rw [hproj]

/-- **The Dirichlet form of `L`**: `⟪L f, f⟫ = ∫ f′² dγ` for `f` as in
`mem_graph_ornsteinUhlenbeckL2`. -/
theorem inner_ornsteinUhlenbeck_toLp {f f₁ f₂ : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f₁ x) x) (hd₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hf : MemLp f 2 γ)
    (hf₁ : MemLp f₁ 2 γ) (hf₂ : MemLp f₂ 2 γ) (hx : MemLp (fun x => x * f₁ x) 2 γ) :
    inner ℝ ((hf₂.neg.add hx).toLp (fun x => -f₂ x + x * f₁ x)) (hf.toLp f) = ∫ x, f₁ x ^ 2 ∂γ := by
  set A : ℕ → ℝ := fun j => ∫ x, aeval x (hermite j) * f x ∂γ
  have hP := hasSum_integral_aeval_hermite_mul_sq hf₁
  simp_rw [integral_aeval_hermite_mul_deriv hd hf hf₁] at hP
  have hP' : HasSum (fun j : ℕ => (j : ℝ) * A j ^ 2 / j.factorial) (∫ x, f₁ x ^ 2 ∂γ) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    refine hP.congr_fun fun k => ?_
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simp only [A, Nat.factorial_succ]
    push_cast
    field_simp
  refine (hermiteGaussHilbertBasis.hasSum_inner_mul_inner _ _).unique (hP'.congr_fun fun j => ?_)
  have hk : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp, real_inner_smul_right,
    real_inner_smul_left, real_inner_comm, inner_hermiteGaussLp_toLp, inner_hermiteGaussLp_toLp,
    integral_aeval_hermite_mul_ornsteinUhlenbeck hd hd₁ hf hf₁ hf₂ hx]
  simp only [A]
  field_simp
  rw [Real.sq_sqrt hk.le]
  ring

/-- `⟪eₖ, Pₜ G⟫ = e^{−kt} ⟪eₖ, G⟫`. -/
theorem inner_hermiteGaussHilbertBasis_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (G : Lp ℝ 2 γ) :
    inner ℝ (hermiteGaussHilbertBasis k) (ornsteinUhlenbeckSemigroup t G) =
      rexp (-(k * t)) * inner ℝ (hermiteGaussHilbertBasis k) G := by
  rw [coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp, real_inner_smul_left,
    real_inner_smul_left, ornsteinUhlenbeckSemigroup, ← inner_diagonalCalc_left
      hermiteGaussLine_isHilbertSum _ (abs_ornsteinUhlenbeckMultiplier_le ht),
    ← ornsteinUhlenbeckSemigroup, ornsteinUhlenbeckSemigroup_hermiteGaussLp ht, real_inner_smul_left]
  ring

/-- `⟪F, Pₜ G⟫ = ∑ₖ e^{−kt} ⟪F, eₖ⟫ ⟪eₖ, G⟫`. -/
theorem hasSum_inner_ornsteinUhlenbeckSemigroup_right {t : ℝ} (ht : 0 ≤ t) (F G : Lp ℝ 2 γ) :
    HasSum (fun k : ℕ => rexp (-(k * t)) * (inner ℝ F (hermiteGaussHilbertBasis k) *
      inner ℝ (hermiteGaussHilbertBasis k) G)) (inner ℝ F (ornsteinUhlenbeckSemigroup t G)) := by
  refine (hermiteGaussHilbertBasis.hasSum_inner_mul_inner F _).congr_fun fun k => ?_
  rw [inner_hermiteGaussHilbertBasis_ornsteinUhlenbeckSemigroup ht]
  ring

/-- The covariance identity in Hermite coefficients: `∫_0^∞ e^{−t} ⟪F, Pₜ G⟫ dt = ∑ₖ ⟪F, eₖ⟫ ⟪eₖ, G⟫/(k + 1)` for
`F`, `G ∈ L²(γ)`. -/
theorem hasSum_integral_exp_inner_ornsteinUhlenbeckSemigroup (F G : Lp ℝ 2 γ) :
    HasSum (fun k : ℕ => inner ℝ F (hermiteGaussHilbertBasis k) *
      inner ℝ (hermiteGaussHilbertBasis k) G / (k + 1))
      (∫ t in Ioi 0, rexp (-t) * inner ℝ F (ornsteinUhlenbeckSemigroup t G)) := by
  set c : ℕ → ℝ := fun k => inner ℝ F (hermiteGaussHilbertBasis k) *
    inner ℝ (hermiteGaussHilbertBasis k) G
  have hc : Summable fun k => |c k| :=
    summable_abs_iff.2 (hermiteGaussHilbertBasis.summable_inner_mul_inner F G)
  set Φ : ℕ → ℝ → ℝ := fun k t => rexp (-((k + 1) * t)) * c k
  have hneg : ∀ k : ℕ, -((k : ℝ) + 1) < 0 := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hint : ∀ k, Integrable (Φ k) (volume.restrict (Ioi 0)) := fun k => by
    have := (integrableOn_exp_mul_Ioi (hneg k) 0).mul_const (c k)
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [Φ]; ring_nf
  have hval : ∀ k, ∫ t in Ioi 0, Φ k t = c k / (k + 1) := fun k => by
    simp only [Φ]
    rw [integral_mul_const, show (fun t : ℝ => rexp (-((k + 1) * t))) =
      fun t => rexp (-((k : ℝ) + 1) * t) from funext fun t => by ring_nf,
      integral_exp_mul_Ioi (hneg k)]
    have : -(1 : ℝ) + -k ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    simp
    field_simp
    ring
  have hnorm : ∀ k, ∫ t in Ioi 0, ‖Φ k t‖ = |c k| / (k + 1) := fun k => by
    have : (fun t => ‖Φ k t‖) = fun t => rexp (-((k + 1) * t)) * |c k| := funext fun t => by
      simp only [Φ, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [this, integral_mul_const, show (fun t : ℝ => rexp (-((k + 1) * t))) =
      fun t => rexp (-((k : ℝ) + 1) * t) from funext fun t => by ring_nf,
      integral_exp_mul_Ioi (hneg k)]
    have : -(1 : ℝ) + -k ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    simp
    field_simp
    ring
  have hsum : Summable fun k => ∫ t in Ioi 0, ‖Φ k t‖ := by
    simp_rw [hnorm]
    refine hc.of_nonneg_of_le (fun k => by positivity) fun k => ?_
    exact div_le_self (abs_nonneg _) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  simp_rw [hval] at h
  convert h using 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [← (hasSum_inner_ornsteinUhlenbeckSemigroup_right ht.le F G).tsum_eq, ← tsum_mul_left]
  congr 1
  funext k
  simp only [Φ, c]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- `⟪eₖ, F⟫ = ∫ Heₖ f dγ/√k!` for the class `F` of `f`. -/
theorem inner_hermiteGaussHilbertBasis_toLp {f : ℝ → ℝ} (hf : MemLp f 2 γ) (k : ℕ) :
    inner ℝ (hermiteGaussHilbertBasis k) (hf.toLp f) =
      (∫ x, aeval x (hermite k) * f x ∂γ) / √(k.factorial : ℝ) := by
  rw [coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp, real_inner_smul_left,
    inner_hermiteGaussLp_toLp, inv_mul_eq_div]

/-- **The covariance identity** for the Gaussian measure: for `f`, `g` differentiable with `f`, `f′`,
`g`, `g′ ∈ L²(γ)`, `Cov_γ(f, g) = ∫_0^∞ e^{−t} ∫ f′ Pₜ g′ dγ dt`. -/
theorem integral_mul_sub_mul_integral_eq {f f₁ g g₁ : ℝ → ℝ} (hdf : ∀ x, HasDerivAt f (f₁ x) x)
    (hdg : ∀ x, HasDerivAt g (g₁ x) x) (hf : MemLp f 2 γ) (hf₁ : MemLp f₁ 2 γ) (hg : MemLp g 2 γ)
    (hg₁ : MemLp g₁ 2 γ) :
    ∫ x, f x * g x ∂γ - (∫ x, f x ∂γ) * ∫ x, g x ∂γ =
      ∫ t in Ioi 0, rexp (-t) * inner ℝ (hf₁.toLp f₁) (ornsteinUhlenbeckSemigroup t (hg₁.toLp g₁)) := by
  set A : ℕ → ℝ := fun j => ∫ x, aeval x (hermite j) * f x ∂γ
  set B : ℕ → ℝ := fun j => ∫ x, aeval x (hermite j) * g x ∂γ
  -- polarized Parseval: `∫ f g dγ = ∑ⱼ Aⱼ Bⱼ/j!`
  have hP : HasSum (fun j : ℕ => A j * B j / j.factorial) (∫ x, f x * g x ∂γ) := by
    have h := hermiteGaussHilbertBasis.hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)
    have hfg : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂γ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
      rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
      simp
    rw [hfg] at h
    refine h.congr_fun fun j => ?_
    have hk : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
    rw [real_inner_comm, inner_hermiteGaussHilbertBasis_toLp, inner_hermiteGaussHilbertBasis_toLp]
    simp only [A, B]
    field_simp
    rw [Real.sq_sqrt hk.le]
  have hA0 : A 0 = ∫ x, f x ∂γ := by simp [A, hermite_zero]
  have hB0 : B 0 = ∫ x, g x ∂γ := by simp [B, hermite_zero]
  have hshift := (hasSum_nat_add_iff' 1).2 hP
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one]
    at hshift
  rw [← hA0, ← hB0]
  refine hshift.unique ((hasSum_integral_exp_inner_ornsteinUhlenbeckSemigroup _ _).congr_fun
    fun k => ?_)
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [real_inner_comm, inner_hermiteGaussHilbertBasis_toLp, inner_hermiteGaussHilbertBasis_toLp,
    integral_aeval_hermite_mul_deriv hdf hf hf₁, integral_aeval_hermite_mul_deriv hdg hg hg₁]
  simp only [A, B, Nat.factorial_succ]
  push_cast
  field_simp
  rw [Real.sq_sqrt hk.le]

end ClassicalAnalysis
