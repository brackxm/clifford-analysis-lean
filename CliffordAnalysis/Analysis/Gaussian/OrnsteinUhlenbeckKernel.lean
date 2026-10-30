/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.OrnsteinUhlenbeck
public import CliffordAnalysis.Analysis.Gaussian.MehlerFormula


/-!
# Mehler's formula for the Ornstein–Uhlenbeck semigroup on `L²(γ)`

The Ornstein–Uhlenbeck semigroup `Pₜ = e^{−tL}` of `Analysis/Gaussian/OrnsteinUhlenbeck.lean` is, on all of
`L²(γ)` and not only on the Hermite polynomials, Mehler's integral operator:

* `ae_eq_of_hasSum_hermiteGaussHilbertBasis` — an `L²(γ)` Hermite series converging pointwise to `g`
  is `g` almost everywhere;
* `ouKernel`, `coeFn_ouKernelLp`, `memLp_ouKernel` — **Mehler's kernel**
  `Kᵣ(x, v) = (1 − r²)^{−1/2} exp((2rxv − r²(x² + v²))/(2(1 − r²)))`, `0 < r < 1`, the sum in `L²(γ)`
  of its Hermite series `∑ⱼ rʲ Heⱼ(x) Heⱼ/j!` by Mehler's formula for the `Heⱼ`
  (`hasSum_hermite_mehler`);
* `hasSum_integral_ouKernel_mul` — `∫ Kᵣ(x, v) F(v) dγ(v) = ∑ⱼ rʲ ⟪eⱼ, F⟫ eⱼ(x)` for every `x`,
  `eⱼ = Heⱼ/√j!`;
* `ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel` — **`Pₜ` is the integral operator with
  kernel `K_{e^{−t}}`**: `(Pₜ F)(x) = ∫ K_{e^{−t}}(x, v) F(v) dγ(v)` a.e., for every `F ∈ L²(γ)`,
  `t > 0`;
* `gaussianPDFReal_mul_ouKernel`, `ornsteinUhlenbeckSemigroup_ae_eq_integral` — `φ(v) Kᵣ(x, v)` is the
  density of `N(r x, 1 − r²)`, so **`(Pₜ F)(x) = ∫ F(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)` a.e.**;
* `ornsteinUhlenbeckSemigroup_nonneg` — **`Pₜ` preserves positivity**, `Kᵣ > 0`;
* `norm_ouKernelLp_sq`, `abs_ornsteinUhlenbeckSemigroup_le` — `‖Kᵣ(x, ·)‖² = K_{r²}(x, x)`, so
  **`|(Pₜ F)(x)| ≤ √(K_{r²}(x, x)) ‖F‖` a.e.**, `K_{r²}(x, x) = (1 − r⁴)^{−1/2} exp(r² x²/(1 + r²))`
  (`ouKernel_sq_diag`);
* `map_prod_gaussianReal` — the rotation invariance of `γ ⊗ γ`: `(x, y) ↦ a x + b y` maps it to `γ`
  for `a² + b² = 1`;
* `lintegral_enorm_ornsteinUhlenbeckSemigroup_rpow_le`, `eLpNorm_ornsteinUhlenbeckSemigroup_le`,
  `eLpNorm_top_ornsteinUhlenbeckSemigroup_le` — **`Pₜ` is a contraction of every `Lᵖ(γ)`**,
  `‖Pₜ F‖_p ≤ ‖F‖_p` for `1 ≤ p ≤ ∞`, by Jensen's inequality (`lintegral_enorm_rpow_le`) in Mehler's
  formula;
* `isCompactOperator_ornsteinUhlenbeckSemigroup`, `hasSum_inner_ornsteinUhlenbeckSemigroup` —
  **`Pₜ` is compact and trace class** for `t > 0`, `∑ₖ ⟪Pₜ eₖ, eₖ⟫ = (1 − e^{−t})⁻¹`;
* `integral_ouKernel_diag`, `integral_norm_ouKernelLp_sq` — **the kernel trace is the spectral
  trace**, `∫ Kᵣ(x, x) dγ(x) = (1 − r)⁻¹`, and `∫ ‖Kᵣ(x, ·)‖² dγ(x) = (1 − r²)⁻¹`, from
  `∫ e^{a x²} dγ = (1 − 2a)^{−1/2}` (`integral_exp_mul_sq_gaussianReal`);
* `inner_ouKernelLp_ouKernelLp`, `integral_ouKernel_mul_ouKernel` — **the Chapman–Kolmogorov
  equation** `∫ Kᵣ(x, z) Kₛ(z, y) dγ(z) = K_{rs}(x, y)`;
* `continuous_ouKernelLp`, `exists_continuous_ae_eq_ornsteinUhlenbeckSemigroup` — **`Pₜ` is strong
  Feller**: `x ↦ Kᵣ(x, ·)` is continuous into `L²(γ)`, so `Pₜ F` has a continuous representative;
* `integral_ouKernel_mul_pos`, `exists_continuous_pos_ae_eq_ornsteinUhlenbeckSemigroup` — **`Pₜ` is
  positivity improving**: `F ≥ 0`, `F ≠ 0` give a continuous representative of `Pₜ F` that is
  everywhere positive;
* `tendsto_integral_ouKernel_mul` — **pointwise convergence to equilibrium**: that representative
  tends to `∫ F dγ` at every `x` as `t → ∞`, `‖Kᵣ(x, ·) − 1‖² = K_{r²}(x, x) − 1`;
* `pow_mul_aeval_hermite_sq_div_le`, `aeval_hermite_sq_le` — the growth bound
  `r²ᵏ Heₖ(x)²/k! ≤ (1 − r⁴)^{−1/2} exp(r² x²/(1 + r²))`, a term of Mehler's formula at `r²`, so
  `Heₙ(x)² ≤ e √(n + 1) n! e^{x²/2}` and `hₖ(y)² ≤ e √(k + 1) 2ᵏ k!` (`hermiteFunction_sq_le`);
* `integral_aeval_hermite_mul_exp` — the Hermite coefficients `∫ Heₙ e^{ax} dγ = aⁿ e^{a²/2}`;
* `ornsteinUhlenbeckSemigroup_exp_ae_eq`, `sub_one_le_exp_mul_sub_one` — `Pₜ eˣ = e^{e^{−t} x + (1 −
  e^{−2t})/2}`, and **Nelson's time is sharp**: `‖Pₜ eˣ‖_q ≤ ‖eˣ‖_p`, `p, q ≥ 1`, forces
  `q − 1 ≤ e^{2t} (p − 1)`;
* `gaussianReal_Ioi_pos`, `eLpNorm_top_ornsteinUhlenbeckSemigroup_exp` — **`Pₜ` is not
  ultracontractive**: `Pₜ eˣ` is not essentially bounded;
* `hasDerivAt_integral_comp_ornsteinUhlenbeck`, `exists_hasDerivAt_ornsteinUhlenbeckSemigroup` —
  **the commutation relation `(Pₜ f)′ = e^{−t} Pₜ f′`** for `f` with bounded derivative, by
  differentiation under Mehler's integral (`ornsteinUhlenbeckSemigroup_toLp_ae_eq`);
* `sq_mul_integral_comp_le`, `exists_sq_deriv_le_ornsteinUhlenbeckSemigroup` — **the Bakry–Émery
  gradient bound** `|(Pₜ f)′|² ≤ e^{−2t} Pₜ(f′²)` and `|(Pₜ f)′| ≤ e^{−t} sup |f′|`, pointwise;
* `exists_local_poincare_ornsteinUhlenbeckSemigroup`,
  `exists_reverse_local_poincare_ornsteinUhlenbeckSemigroup` — **the local and reverse local
  Poincaré inequalities** `Pₜ(f²) − (Pₜ f)² ≤ (1 − e^{−2t}) Pₜ(f′²)` and
  `(1 − e^{−2t}) |(Pₜ f)′|² ≤ e^{−2t} (Pₜ(f²) − (Pₜ f)²)`, from the Gaussian Poincaré inequality and
  Cauchy–Schwarz against `x` (`sq_integral_id_mul_le`) along `y ↦ f(e^{−t} x + √(1 − e^{−2t}) y)`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory Filter Topology
open scoped ENNReal

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- The basis vector `eⱼ = Heⱼ/√j!` pointwise. -/
theorem coeFn_hermiteGaussHilbertBasis (j : ℕ) :
    (hermiteGaussHilbertBasis j : ℝ → ℝ) =ᵐ[γ] fun v => (√(j.factorial : ℝ))⁻¹ * aeval v (hermite j) := by
  rw [coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp]
  filter_upwards [Lp.coeFn_smul (√(j.factorial : ℝ))⁻¹ (hermiteGaussLp j),
    (memLp_aeval_gaussianReal (hermite j)).coeFn_toLp] with v h1 h2
  rw [h1, Pi.smul_apply, hermiteGaussLp, h2, smul_eq_mul]

/-- An `L²(γ)` Hermite series that converges pointwise to `g` is `g` almost everywhere. -/
theorem ae_eq_of_hasSum_hermiteGaussHilbertBasis {c : ℕ → ℝ} {G : Lp ℝ 2 γ}
    (hL2 : HasSum (fun j => c j • hermiteGaussHilbertBasis j) G) {g : ℝ → ℝ}
    (hg : ∀ v, HasSum (fun j => c j * ((√(j.factorial : ℝ))⁻¹ * aeval v (hermite j))) (g v)) :
    (G : ℝ → ℝ) =ᵐ[γ] g := by
  set S : ℕ → Lp ℝ 2 γ := fun N => ∑ j ∈ Finset.range N, c j • hermiteGaussHilbertBasis j
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (p := 2) hL2.tendsto_sum_nat).exists_seq_tendsto_ae
  have hk := ae_all_iff.2 coeFn_hermiteGaussHilbertBasis
  have hsm : ∀ᵐ v ∂γ, ∀ j, ((c j • hermiteGaussHilbertBasis j : Lp ℝ 2 γ) : ℝ → ℝ) v =
      c j * (hermiteGaussHilbertBasis j : ℝ → ℝ) v :=
    ae_all_iff.2 fun j => (Lp.coeFn_smul (c j) (hermiteGaussHilbertBasis j)).mono fun v hv => by
      rw [hv, Pi.smul_apply, smul_eq_mul]
  have hsum : ∀ᵐ v ∂γ, ∀ N, (S N : ℝ → ℝ) v =
      ∑ j ∈ Finset.range N, ((c j • hermiteGaussHilbertBasis j : Lp ℝ 2 γ) : ℝ → ℝ) v :=
    ae_all_iff.2 fun N => Lp.coeFn_fun_finsetSum _ _
  filter_upwards [hae, hk, hsm, hsum] with v h1 h2 h3 h4
  have h5 := ((hg v).tendsto_sum_nat).comp hns.tendsto_atTop
  have h6 : (fun i => (S (ns i) : ℝ → ℝ) v) =
      fun i => ∑ j ∈ Finset.range (ns i), c j * ((√(j.factorial : ℝ))⁻¹ * aeval v (hermite j)) := by
    funext i
    rw [h4]
    exact Finset.sum_congr rfl fun j _ => by rw [h3, h2]
  change Tendsto (fun i => (S (ns i) : ℝ → ℝ) v) atTop _ at h1
  rw [h6] at h1
  exact tendsto_nhds_unique h1 h5

/-- **Mehler's kernel of the Ornstein–Uhlenbeck semigroup** with respect to `γ`, `r = e^{−t}`:
`(1 − r²)^{−1/2} exp((2rxv − r²(x² + v²))/(2(1 − r²)))`. -/
def ouKernel (r x v : ℝ) : ℝ :=
  (√(1 - r ^ 2))⁻¹ * rexp ((2 * r * x * v - r ^ 2 * (x ^ 2 + v ^ 2)) / (2 * (1 - r ^ 2)))

/-- `v ↦ Kᵣ(x, v)` is continuous. -/
theorem continuous_ouKernel (r x : ℝ) : Continuous fun v => ouKernel r x v := by
  unfold ouKernel; fun_prop

/-- The Hermite coefficients `rʲ Heⱼ(x)/√j!` of `ouKernel r x`. -/
def ouKernelCoeff (r x : ℝ) (j : ℕ) : ℝ := r ^ j * aeval x (hermite j) / √(j.factorial : ℝ)

theorem memℓp_ouKernelCoeff {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : ℝ) :
    Memℓp (ouKernelCoeff r x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have h := (hasSum_hermite_mehler (r := r ^ 2) (by positivity) (by nlinarith) x x).summable
  refine h.congr fun j => ?_
  have hk : (0 : ℝ) ≤ j.factorial := by positivity
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ouKernelCoeff, div_pow,
    Real.sq_sqrt hk, ← pow_mul, mul_pow, ← pow_mul]
  ring

/-- `ouKernel r x` as a class in `L²(γ)`, through its Hermite series. -/
def ouKernelLp {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : ℝ) : Lp ℝ 2 γ :=
  hermiteGaussHilbertBasis.repr.symm ⟨ouKernelCoeff r x, memℓp_ouKernelCoeff h0 h1 x⟩

/-- The class `ouKernelLp` is `v ↦ Kᵣ(x, v)`. -/
theorem coeFn_ouKernelLp {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : ℝ) :
    (ouKernelLp h0 h1 x : ℝ → ℝ) =ᵐ[γ] fun v => ouKernel r x v := by
  refine ae_eq_of_hasSum_hermiteGaussHilbertBasis
    (hermiteGaussHilbertBasis.hasSum_repr_symm ⟨ouKernelCoeff r x, memℓp_ouKernelCoeff h0 h1 x⟩)
    fun v => (hasSum_hermite_mehler h0 h1 x v).congr_fun fun j => ?_
  have hk : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hs := Real.mul_self_sqrt hk.le
  have hs' : √(j.factorial : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  change ouKernelCoeff r x j * _ = _
  rw [ouKernelCoeff]
  field_simp
  rw [Real.sq_sqrt hk.le]; ring

/-- `v ↦ Kᵣ(x, v)` lies in `L²(γ)`. -/
theorem memLp_ouKernel {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : ℝ) :
    MemLp (fun v => ouKernel r x v) 2 γ :=
  (Lp.memLp (ouKernelLp h0 h1 x)).ae_eq (coeFn_ouKernelLp h0 h1 x)

/-- `⟪Kᵣ(x, ·), F⟫ = ∫ Kᵣ(x, v) F(v) dγ(v)`. -/
theorem inner_ouKernelLp {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : ℝ) (F : Lp ℝ 2 γ) :
    inner ℝ (ouKernelLp h0 h1 x) F = ∫ v, ouKernel r x v * F v ∂γ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ouKernelLp h0 h1 x] with v hv
  rw [hv, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

/-- **The Hermite expansion of `∫ Kᵣ(x, v) F(v) dγ(v)`**, for every `x`. -/
theorem hasSum_integral_ouKernel_mul {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (F : Lp ℝ 2 γ) (x : ℝ) :
    HasSum (fun j => ouKernelCoeff r x j * inner ℝ (hermiteGaussHilbertBasis j) F)
      (∫ v, ouKernel r x v * F v ∂γ) := by
  rw [← inner_ouKernelLp h0 h1]
  refine (hermiteGaussHilbertBasis.hasSum_inner_mul_inner _ F).congr_fun fun j => ?_
  rw [real_inner_comm _ (ouKernelLp h0 h1 x),
    ← hermiteGaussHilbertBasis.repr_apply_apply (ouKernelLp h0 h1 x), ouKernelLp,
    LinearIsometryEquiv.apply_symm_apply]

/-- The projection onto `ℝ Heⱼ` is `F ↦ ⟪eⱼ, F⟫ eⱼ`. -/
theorem starProjection_hermiteGaussLine (j : ℕ) (F : Lp ℝ 2 γ) :
    (hermiteGaussLine j).starProjection F =
      inner ℝ (hermiteGaussHilbertBasis j) F • hermiteGaussHilbertBasis j := by
  have hk : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have hn : ‖hermiteGaussLp j‖ ^ 2 = j.factorial := by
    rw [← real_inner_self_eq_norm_sq, inner_hermiteGaussLp]; simp
  change (ℝ ∙ hermiteGaussLp j).starProjection F = _
  rw [Submodule.starProjection_singleton, coe_hermiteGaussHilbertBasis,
    normalizedHermiteGaussLp, real_inner_smul_left, smul_smul, hn]
  congr 1
  field_simp
  rw [Real.sq_sqrt hk.le]
  rfl

/-- **`Pₜ` is the integral operator with Mehler's kernel**: for every `F ∈ L²(γ)` and `t > 0`,
`(Pₜ F)(x) = ∫ Kᵣ(x, v) F(v) dγ(v)` for `γ`-almost every `x`, `r = e^{−t}`. -/
theorem ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ) :
    (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) =ᵐ[γ]
      fun x => ∫ v, ouKernel (rexp (-t)) x v * F v ∂γ := by
  have h0 : 0 < rexp (-t) := Real.exp_pos _
  have h1 : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set d : ℕ → ℝ := fun j => rexp (-t) ^ j * inner ℝ (hermiteGaussHilbertBasis j) F
  refine ae_eq_of_hasSum_hermiteGaussHilbertBasis (c := d) ?_ fun x =>
    (hasSum_integral_ouKernel_mul h0 h1 F x).congr_fun fun j => ?_
  · refine (hasSum_diagonalCalc hermiteGaussLine_isHilbertSum _
      (abs_ornsteinUhlenbeckMultiplier_le ht.le) F).congr_fun fun j => ?_
    rw [calcTerm, starProjection_hermiteGaussLine, smul_smul, ornsteinUhlenbeckMultiplier,
      max_eq_left (Nat.cast_nonneg j)]
    congr 1
    simp only [d]
    rw [← Real.exp_nat_mul]
    congr 2; ring
  · simp only [d, ouKernelCoeff]
    ring

/-- `φ(v) Kᵣ(x, v)` is the density of `N(r x, 1 − r²)`. -/
theorem gaussianPDFReal_mul_ouKernel {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x v : ℝ) :
    gaussianPDFReal 0 1 v * ouKernel r x v =
      gaussianPDFReal (r * x) (1 - r ^ 2).toNNReal v := by
  have hb : 0 < 1 - r ^ 2 := by nlinarith
  have h2 : 0 < 2 * π := by positivity
  simp only [gaussianPDFReal, ouKernel, NNReal.coe_one, Real.coe_toNNReal _ hb.le, mul_one]
  rw [Real.sqrt_mul h2.le, mul_inv, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **Mehler's formula for `Pₜ` on all of `L²(γ)`**: for every `F ∈ L²(γ)` and `t > 0`,
`(Pₜ F)(x) = ∫ F(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)` for `γ`-almost every `x`. -/
theorem ornsteinUhlenbeckSemigroup_ae_eq_integral {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ) :
    (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) =ᵐ[γ]
      fun x => ∫ y, F (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ := by
  set r := rexp (-t)
  have h0 : 0 < r := Real.exp_pos _
  have h1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hr2 : rexp (-(2 * t)) = r ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb : 0 < 1 - r ^ 2 := by nlinarith
  refine (ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel ht F).mono fun x hx => ?_
  rw [hx, hr2]
  set b : NNReal := (1 - r ^ 2).toNNReal
  have hb0 : b ≠ 0 := (Real.toNNReal_pos.2 hb).ne'
  have hmap : (γ).map (fun y => r * x + √(1 - r ^ 2) * y) = gaussianReal (r * x) b := by
    rw [show (fun y => r * x + √(1 - r ^ 2) * y) = (r * x + ·) ∘ (√(1 - r ^ 2) * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [b, Real.sq_sqrt hb.le, abs_le.2 ⟨by linarith, h1.le⟩]
  have hF : AEStronglyMeasurable (F : ℝ → ℝ) (gaussianReal (r * x) b) :=
    (Lp.aestronglyMeasurable F).mono_ac ((gaussianReal_absolutelyContinuous _ hb0).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero))
  rw [← hmap] at hF
  show ∫ v, ouKernel r x v * F v ∂γ = ∫ y, F (r * x + √(1 - r ^ 2) * y) ∂γ
  rw [← integral_map (by fun_prop) hF, hmap, integral_gaussianReal_eq_integral_smul hb0,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1
  funext v
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, gaussianPDFReal_mul_ouKernel h0 h1]

/-- Mehler's kernel is positive. -/
theorem ouKernel_pos (r x v : ℝ) (h1 : r ^ 2 < 1) : 0 < ouKernel r x v := by
  unfold ouKernel
  have : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- **`Pₜ` preserves positivity**: `F ≥ 0` a.e. gives `Pₜ F ≥ 0` a.e. -/
theorem ornsteinUhlenbeckSemigroup_nonneg {t : ℝ} (ht : 0 < t) {F : Lp ℝ 2 γ}
    (hF : 0 ≤ᵐ[γ] (F : ℝ → ℝ)) : 0 ≤ᵐ[γ] (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) := by
  have h1 : rexp (-t) ^ 2 < 1 := by
    have := Real.exp_lt_one_iff.2 (show -t < 0 by linarith)
    nlinarith [Real.exp_pos (-t)]
  filter_upwards [ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel ht F] with x hx
  rw [hx]
  exact integral_nonneg_of_ae (hF.mono fun v hv => mul_nonneg (ouKernel_pos _ x v h1).le hv)

/-- `‖Kᵣ(x, ·)‖² = K_{r²}(x, x)` in `L²(γ)`. -/
theorem norm_ouKernelLp_sq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (x : ℝ) :
    ‖ouKernelLp h0 h1 x‖ ^ 2 = ouKernel (r ^ 2) x x := by
  have h := lp.hasSum_norm (p := 2) (by norm_num)
    (⟨ouKernelCoeff r x, memℓp_ouKernelCoeff h0 h1 x⟩ : lp (fun _ : ℕ => ℝ) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [ouKernelLp, LinearIsometryEquiv.norm_map]
  refine h.unique ((hasSum_hermite_mehler (r := r ^ 2) (by positivity) (by nlinarith) x x).congr_fun
    fun j => ?_)
  have hk : (0 : ℝ) ≤ j.factorial := by positivity
  rw [Real.norm_eq_abs, sq_abs, ouKernelCoeff, div_pow, Real.sq_sqrt hk, mul_pow, ← pow_mul,
    ← pow_mul]
  ring_nf

/-- `K_{r²}(x, x) = (1 − r⁴)^{−1/2} exp(r² x²/(1 + r²))`. -/
theorem ouKernel_sq_diag {r : ℝ} (h1 : r ^ 2 < 1) (x : ℝ) :
    ouKernel (r ^ 2) x x = (√(1 - r ^ 4))⁻¹ * rexp (r ^ 2 * x ^ 2 / (1 + r ^ 2)) := by
  have h4 : 0 < 1 - r ^ 4 := by nlinarith [sq_nonneg r]
  rw [ouKernel, ← pow_mul]
  congr 2
  have : 0 < 1 + r ^ 2 := by positivity
  field_simp
  ring

/-- **The pointwise Gaussian bound**: for `F ∈ L²(γ)` and `t > 0`,
`|(Pₜ F)(x)| ≤ √(K_{r²}(x, x)) ‖F‖` for `γ`-almost every `x`, `r = e^{−t}`, where
`K_{r²}(x, x) = (1 − r⁴)^{−1/2} exp(r² x²/(1 + r²))` (`ouKernel_sq_diag`). -/
theorem abs_ornsteinUhlenbeckSemigroup_le {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ) :
    ∀ᵐ x ∂γ, |(ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) x| ≤
      √(ouKernel (rexp (-t) ^ 2) x x) * ‖F‖ := by
  have h0 : 0 < rexp (-t) := Real.exp_pos _
  have h1 : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  filter_upwards [ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel ht F] with x hx
  rw [hx, ← inner_ouKernelLp h0 h1, ← norm_ouKernelLp_sq h0 h1, Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

/-- **The rotation invariance of `γ ⊗ γ`**: for `a² + b² = 1`, `(x, y) ↦ a x + b y` maps `γ ⊗ γ`
to `γ`. -/
theorem map_prod_gaussianReal {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((γ).prod γ).map (fun q : ℝ × ℝ => a * q.1 + b * q.2) = γ := by
  have h1 : (fun q : ℝ × ℝ => a * q.1 + b * q.2) =
      (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (a * ·) (b * ·) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_mul]
  change _ ∗ _ = _
  rw [gaussianReal_conv_gaussianReal]
  congr 1
  · simp
  · ext; simp [hab]

/-- Jensen's inequality for `‖·‖ₑ^p`, `p ≥ 1`, on the probability space `(ℝ, γ)`. -/
theorem lintegral_enorm_rpow_le {p : ℝ} (hp : 1 ≤ p) {h : ℝ → ℝ} (hh : AEStronglyMeasurable h γ) :
    (∫⁻ y, ‖h y‖ₑ ∂γ) ^ p ≤ ∫⁻ y, ‖h y‖ₑ ^ p ∂γ := by
  have h1 := eLpNorm'_le_eLpNorm'_of_exponent_le zero_lt_one hp γ hh
  rw [eLpNorm'_eq_lintegral_enorm, eLpNorm'_eq_lintegral_enorm] at h1
  simp only [ENNReal.rpow_one, div_one] at h1
  calc (∫⁻ y, ‖h y‖ₑ ∂γ) ^ p ≤ ((∫⁻ y, ‖h y‖ₑ ^ p ∂γ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h1 (by linarith)
    _ = ∫⁻ y, ‖h y‖ₑ ^ p ∂γ := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]

/-- **`Pₜ` is a contraction of every `Lᵖ(γ)`**, `1 ≤ p < ∞`: for `F ∈ L²(γ)` and `t > 0`,
`∫ |Pₜ F|ᵖ dγ ≤ ∫ |F|ᵖ dγ`, by Jensen's inequality in Mehler's formula and the rotation
invariance of `γ ⊗ γ`. -/
theorem lintegral_enorm_ornsteinUhlenbeckSemigroup_rpow_le {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ‖(ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) x‖ₑ ^ p ∂γ ≤ ∫⁻ x, ‖(F : ℝ → ℝ) x‖ₑ ^ p ∂γ := by
  set a := rexp (-t)
  set b := √(1 - rexp (-(2 * t)))
  have ha2 : a ^ 2 = rexp (-(2 * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb2 : b ^ 2 = 1 - rexp (-(2 * t)) :=
    Real.sq_sqrt (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2]; ring
  set φ : ℝ × ℝ → ℝ := fun q => a * q.1 + b * q.2
  have hφ : Measurable φ := by fun_prop
  have hmap := map_prod_gaussianReal hab
  set g := (Lp.aestronglyMeasurable F).mk (F : ℝ → ℝ)
  have hg : StronglyMeasurable g := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk
  have hFg : (F : ℝ → ℝ) =ᵐ[γ] g := (Lp.aestronglyMeasurable F).ae_eq_mk
  -- for a.e. `x`, `y ↦ F(a x + b y)` and `y ↦ g(a x + b y)` agree `γ`-a.e.
  have hFg2 : ∀ᵐ x ∂γ, ∀ᵐ y ∂γ, (F : ℝ → ℝ) (a * x + b * y) = g (a * x + b * y) := by
    have h' : ∀ᵐ z ∂(((γ).prod γ).map φ), (F : ℝ → ℝ) z = g z := by rw [hmap]; exact hFg
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map hφ.aemeasurable h')
  have hpt : ∀ᵐ x ∂γ, ‖(ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) x‖ₑ ^ p ≤
      ∫⁻ y, ‖g (a * x + b * y)‖ₑ ^ p ∂γ := by
    filter_upwards [ornsteinUhlenbeckSemigroup_ae_eq_integral ht F, hFg2] with x hx hx2
    rw [hx, integral_congr_ae hx2]
    calc ‖∫ y, g (a * x + b * y) ∂γ‖ₑ ^ p ≤ (∫⁻ y, ‖g (a * x + b * y)‖ₑ ∂γ) ^ p :=
          ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) (by linarith)
      _ ≤ _ := lintegral_enorm_rpow_le hp (hg.comp_measurable (by fun_prop)).aestronglyMeasurable
  calc ∫⁻ x, ‖(ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) x‖ₑ ^ p ∂γ
      ≤ ∫⁻ x, ∫⁻ y, ‖g (a * x + b * y)‖ₑ ^ p ∂γ ∂γ := lintegral_mono_ae hpt
    _ = ∫⁻ q, ‖g (φ q)‖ₑ ^ p ∂((γ).prod γ) := by
        exact (lintegral_prod (fun q : ℝ × ℝ => ‖g (φ q)‖ₑ ^ p)
          ((hg.measurable.comp hφ).enorm.pow_const p).aemeasurable).symm
    _ = ∫⁻ z, ‖g z‖ₑ ^ p ∂γ := by
        rw [← lintegral_map (hg.measurable.enorm.pow_const p) hφ, hmap]
    _ = ∫⁻ x, ‖(F : ℝ → ℝ) x‖ₑ ^ p ∂γ :=
        lintegral_congr_ae (hFg.mono fun x hx => by simp only [hx])

/-- **`‖Pₜ F‖_p ≤ ‖F‖_p`** for `1 ≤ p < ∞`, `F ∈ L²(γ)`, `t > 0`. -/
theorem eLpNorm_ornsteinUhlenbeckSemigroup_le {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    eLpNorm (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) p γ ≤ eLpNorm (F : ℝ → ℝ) p γ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hpr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp' hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (Lp.aestronglyMeasurable _),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (Lp.aestronglyMeasurable _)]
  exact ENNReal.rpow_le_rpow (lintegral_enorm_ornsteinUhlenbeckSemigroup_rpow_le ht F hpr)
    (by positivity)

/-- **`‖Pₜ F‖_∞ ≤ ‖F‖_∞`** for `F ∈ L²(γ)`, `t > 0`. -/
theorem eLpNorm_top_ornsteinUhlenbeckSemigroup_le {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ) :
    eLpNorm (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) ∞ γ ≤ eLpNorm (F : ℝ → ℝ) ∞ γ := by
  set a := rexp (-t)
  set b := √(1 - rexp (-(2 * t)))
  have ha2 : a ^ 2 = rexp (-(2 * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb2 : b ^ 2 = 1 - rexp (-(2 * t)) :=
    Real.sq_sqrt (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2]; ring
  set φ : ℝ × ℝ → ℝ := fun q => a * q.1 + b * q.2
  have hφ : Measurable φ := by fun_prop
  set M := eLpNorm (F : ℝ → ℝ) ∞ γ
  have hM : ∀ᵐ z ∂(((γ).prod γ).map φ), ‖(F : ℝ → ℝ) z‖ₑ ≤ M := by
    rw [map_prod_gaussianReal hab]
    simp only [M, eLpNorm_exponent_top (Lp.aestronglyMeasurable F)]
    exact ae_le_eLpNormEssSup (f := (F : ℝ → ℝ))
  have hM2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hφ.aemeasurable hM)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine essSup_le_of_ae_le M ?_
  filter_upwards [ornsteinUhlenbeckSemigroup_ae_eq_integral ht F, hM2] with x hx hx2
  change ‖(ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) x‖ₑ ≤ M
  rw [hx]
  calc ‖∫ y, (F : ℝ → ℝ) (a * x + b * y) ∂γ‖ₑ ≤ ∫⁻ y, ‖(F : ℝ → ℝ) (a * x + b * y)‖ₑ ∂γ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ _, M ∂γ := lintegral_mono_ae hx2
    _ = M := by simp

instance (k : ℕ) : FiniteDimensional ℝ (hermiteGaussLine k) := by
  unfold hermiteGaussLine; infer_instance

/-- **`Pₜ` is a compact operator** for `t > 0`. -/
theorem isCompactOperator_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (ornsteinUhlenbeckSemigroup t) := by
  refine isCompactOperator_diagonalCalc hermiteGaussLine_isHilbertSum _
    (abs_ornsteinUhlenbeckMultiplier_le ht.le) ?_
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht))
  rw [Nat.cofinite_eq_atTop]
  refine h.congr fun k => ?_
  simp [ornsteinUhlenbeckMultiplier]

/-- `Pₜ (c f) = c Pₜ f`. -/
theorem ornsteinUhlenbeckSemigroup_smul {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (f : Lp ℝ 2 γ) :
    ornsteinUhlenbeckSemigroup t (c • f) = c • ornsteinUhlenbeckSemigroup t f :=
  eq_of_starProjection_eq hermiteGaussLine_isHilbertSum fun j => by
    rw [map_smul, ornsteinUhlenbeckSemigroup, ornsteinUhlenbeckSemigroup,
      starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _ (abs_ornsteinUhlenbeckMultiplier_le ht),
      starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _ (abs_ornsteinUhlenbeckMultiplier_le ht),
      map_smul, smul_comm]

/-- **The trace of `Pₜ`**: `∑ₖ ⟪Pₜ eₖ, eₖ⟫ = ∑ₖ e^{−kt} = (1 − e^{−t})⁻¹` for `t > 0`. -/
theorem hasSum_inner_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => inner ℝ (ornsteinUhlenbeckSemigroup t (hermiteGaussHilbertBasis k))
      (hermiteGaussHilbertBasis k)) (1 - rexp (-t))⁻¹ := by
  have hq : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).congr_fun fun k => ?_
  rw [coe_hermiteGaussHilbertBasis, normalizedHermiteGaussLp, ornsteinUhlenbeckSemigroup_smul ht.le,
    ornsteinUhlenbeckSemigroup_hermiteGaussLp ht.le, smul_smul, real_inner_smul_left,
    real_inner_smul_right, inner_hermiteGaussLp]
  simp only [ite_true]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [← Real.exp_nat_mul]
  field_simp
  rw [Real.sq_sqrt hk.le]

/-- `∫ e^{a x²} dγ = (1 − 2a)^{−1/2}` for `a < 1/2`. -/
theorem integral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1 / 2) :
    ∫ x, rexp (a * x ^ 2) ∂γ = (√(1 - 2 * a))⁻¹ := by
  have hb : 0 < 1 / 2 - a := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • rexp (a * x ^ 2) =
      (√(2 * π))⁻¹ * rexp (-(1 / 2 - a) * x ^ 2) := fun x => by
    rw [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    congr 2; ring
  simp_rw [e]
  rw [integral_const_mul, integral_gaussian]
  have h2 : 0 < 2 * π := by positivity
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 h2.le), ← Real.sqrt_inv]
  congr 1
  field_simp

/-- **The kernel trace equals the spectral trace**: `∫ Kᵣ(x, x) dγ(x) = (1 − r)⁻¹ = ∑ₖ rᵏ`,
`0 < r < 1`. -/
theorem integral_ouKernel_diag {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∫ x, ouKernel r x x ∂γ = (1 - r)⁻¹ := by
  have hb : 0 < 1 - r ^ 2 := by nlinarith
  have e : ∀ x, ouKernel r x x = (√(1 - r ^ 2))⁻¹ * rexp (r / (1 + r) * x ^ 2) := fun x => by
    rw [ouKernel]
    congr 2
    have : 0 < 1 + r := by linarith
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_exp_mul_sq_gaussianReal (by rw [div_lt_iff₀ (by linarith)]; linarith)]
  have h2 : 1 - 2 * (r / (1 + r)) = (1 - r) / (1 + r) := by field_simp; ring
  rw [h2, ← mul_inv, ← Real.sqrt_mul hb.le, show (1 - r ^ 2) * ((1 - r) / (1 + r)) = (1 - r) ^ 2 by
    field_simp; ring, Real.sqrt_sq (by linarith)]

/-- **Mehler's kernel is Hilbert–Schmidt**: `∫ ‖Kᵣ(x, ·)‖² dγ(x) = (1 − r²)⁻¹ = ∑ₖ r²ᵏ`. -/
theorem integral_norm_ouKernelLp_sq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∫ x, ‖ouKernelLp h0 h1 x‖ ^ 2 ∂γ = (1 - r ^ 2)⁻¹ := by
  simp_rw [norm_ouKernelLp_sq h0 h1]
  exact integral_ouKernel_diag (by positivity) (by nlinarith)

/-- `⟪Kᵣ(x, ·), Kₛ(y, ·)⟫ = K_{rs}(x, y)`. -/
theorem inner_ouKernelLp_ouKernelLp {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s)
    (hs1 : s < 1) (x y : ℝ) :
    inner ℝ (ouKernelLp hr0 hr1 x) (ouKernelLp hs0 hs1 y) = ouKernel (r * s) x y := by
  have hrs : r * s < 1 := by nlinarith
  refine (hermiteGaussHilbertBasis.hasSum_inner_mul_inner _ _).unique
    ((hasSum_hermite_mehler (by positivity) hrs x y).congr_fun fun k => ?_)
  rw [real_inner_comm _ (ouKernelLp hr0 hr1 x),
    ← hermiteGaussHilbertBasis.repr_apply_apply (ouKernelLp hr0 hr1 x),
    ← hermiteGaussHilbertBasis.repr_apply_apply (ouKernelLp hs0 hs1 y), ouKernelLp, ouKernelLp,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  change ouKernelCoeff r x k * ouKernelCoeff s y k = _
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [ouKernelCoeff, ouKernelCoeff, mul_pow]
  field_simp
  rw [Real.sq_sqrt hk.le]
  ring

/-- **The Chapman–Kolmogorov equation for Mehler's kernel**:
`∫ Kᵣ(x, z) Kₛ(z, y) dγ(z) = K_{rs}(x, y)`, `0 < r, s < 1`. -/
theorem integral_ouKernel_mul_ouKernel {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s)
    (hs1 : s < 1) (x y : ℝ) :
    ∫ z, ouKernel r x z * ouKernel s z y ∂γ = ouKernel (r * s) x y := by
  rw [← inner_ouKernelLp_ouKernelLp hr0 hr1 hs0 hs1, inner_ouKernelLp]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ouKernelLp hs0 hs1 y] with z hz
  rw [hz]
  congr 1
  simp only [ouKernel]
  ring_nf

/-- `x ↦ Kᵣ(x, ·)` is continuous into `L²(γ)`: `‖Kᵣ(y, ·) − Kᵣ(x, ·)‖² = K_{r²}(y, y) −
2 K_{r²}(y, x) + K_{r²}(x, x)`. -/
theorem continuous_ouKernelLp {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Continuous fun x => ouKernelLp h0 h1 x := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hn : ∀ y, ‖ouKernelLp h0 h1 y - ouKernelLp h0 h1 x‖ ^ 2 =
      ouKernel (r * r) y y - 2 * ouKernel (r * r) y x + ouKernel (r * r) x x := fun y => by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_ouKernelLp_ouKernelLp, inner_ouKernelLp_ouKernelLp, inner_ouKernelLp_ouKernelLp]
  have hc : Continuous fun y => ouKernel (r * r) y y - 2 * ouKernel (r * r) y x +
      ouKernel (r * r) x x := by
    unfold ouKernel; fun_prop
  have h2 : Tendsto (fun y => ‖ouKernelLp h0 h1 y - ouKernelLp h0 h1 x‖ ^ 2) (𝓝 x) (𝓝 0) := by
    simp_rw [hn]
    have := hc.tendsto x
    convert this using 2
    ring
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

/-- **Pointwise convergence to equilibrium**: for every `F ∈ L²(γ)` and every `x`, the continuous
representative `∫ K_{e^{−t}}(x, v) F(v) dγ(v)` of `Pₜ F` tends to `∫ F dγ` as `t → ∞`, as
`‖Kᵣ(x, ·) − 1‖² = K_{r²}(x, x) − 1 → 0`. -/
theorem tendsto_integral_ouKernel_mul (F : Lp ℝ 2 γ) (x : ℝ) :
    Tendsto (fun t => ∫ v, ouKernel (rexp (-t)) x v * F v ∂γ) atTop (𝓝 (∫ v, F v ∂γ)) := by
  set e₀ := hermiteGaussHilbertBasis 0
  have he₀F : inner ℝ e₀ F = ∫ v, F v ∂γ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hermiteGaussHilbertBasis 0] with v hv
    rw [real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial, hv]
    simp [hermite_zero]
  have hn₀ : ‖e₀‖ = 1 := hermiteGaussHilbertBasis.orthonormal.1 0
  have hbound : ∀ t, 0 < t → |∫ v, ouKernel (rexp (-t)) x v * F v ∂γ - ∫ v, F v ∂γ| ≤
      √(ouKernel (rexp (-t) ^ 2) x x - 1) * ‖F‖ := fun t ht => by
    have h0 : 0 < rexp (-t) := Real.exp_pos _
    have h1 : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    set K := ouKernelLp h0 h1 x
    have hKe : inner ℝ K e₀ = 1 := by
      rw [real_inner_comm, ← hermiteGaussHilbertBasis.repr_apply_apply]
      simp only [K, ouKernelLp, LinearIsometryEquiv.apply_symm_apply]
      simp [ouKernelCoeff, hermite_zero]
    have hnorm : ‖K - e₀‖ ^ 2 = ouKernel (rexp (-t) ^ 2) x x - 1 := by
      rw [norm_sub_sq_real, norm_ouKernelLp_sq, hKe, hn₀]; ring
    rw [← inner_ouKernelLp h0 h1 x F, ← he₀F, ← inner_sub_left]
    calc |inner ℝ (K - e₀) F| ≤ ‖K - e₀‖ * ‖F‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  have hK : Tendsto (fun t => ouKernel (rexp (-t) ^ 2) x x) atTop (𝓝 1) := by
    have hr : Tendsto (fun t : ℝ => rexp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hc : ContinuousAt (fun r : ℝ => ouKernel (r ^ 2) x x) 0 := by
      unfold ouKernel
      refine ContinuousAt.mul ?_ (Real.continuous_exp.continuousAt.comp
        (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)))
      refine (Continuous.continuousAt (by fun_prop)).inv₀ (by simp)
    have h1 : ouKernel ((0 : ℝ) ^ 2) x x = 1 := by simp [ouKernel]
    have := hc.tendsto.comp hr
    rw [h1] at this
    exact this
  have hB : Tendsto (fun t => √(ouKernel (rexp (-t) ^ 2) x x - 1) * ‖F‖) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto _).comp (hK.sub_const 1)).mul_const ‖F‖
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  exact hbound t ht

/-- **The Ornstein–Uhlenbeck semigroup is strong Feller**: for `t > 0` and every `F ∈ L²(γ)`,
`Pₜ F` has a continuous representative, `x ↦ ∫ K_{e^{−t}}(x, v) F(v) dγ(v)`. -/
theorem exists_continuous_ae_eq_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) =ᵐ[γ] g := by
  have h0 : 0 < rexp (-t) := Real.exp_pos _
  have h1 : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨_, ?_, ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel ht F⟩
  simp_rw [← inner_ouKernelLp h0 h1]
  exact (continuous_ouKernelLp h0 h1).inner continuous_const

/-- **`Pₜ` is positivity improving**: if `F ≥ 0` a.e. and `F ≠ 0`, then for `t > 0` the continuous
representative `x ↦ ∫ K_{e^{−t}}(x, v) F(v) dγ(v)` of `Pₜ F` is strictly positive everywhere. -/
theorem integral_ouKernel_mul_pos {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {F : Lp ℝ 2 γ}
    (hF : 0 ≤ᵐ[γ] (F : ℝ → ℝ)) (hF0 : F ≠ 0) (x : ℝ) :
    0 < ∫ v, ouKernel r x v * F v ∂γ := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hint : Integrable (fun v => ouKernel r x v * F v) γ :=
    (memLp_ouKernel h0 h1 x).integrable_mul (Lp.memLp F)
  have hnn : 0 ≤ᵐ[γ] fun v => ouKernel r x v * F v :=
    hF.mono fun v hv => mul_nonneg (ouKernel_pos r x v hr2).le hv
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support (fun v => ouKernel r x v * F v) = Function.support (F : ℝ → ℝ) := by
    ext v
    simp [(ouKernel_pos r x v hr2).ne']
  rw [hsupp, pos_iff_ne_zero]
  intro h
  apply hF0
  refine Lp.ext ?_
  have h' : (F : ℝ → ℝ) =ᵐ[γ] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    convert h using 2
    ext v; simp [Function.mem_support]
  exact h'.trans (Lp.coeFn_zero ℝ 2 γ).symm

/-- For `t > 0`, `F ≥ 0` a.e. and `F ≠ 0`, `Pₜ F` has a continuous, everywhere positive
representative. -/
theorem exists_continuous_pos_ae_eq_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t)
    {F : Lp ℝ 2 γ} (hF : 0 ≤ᵐ[γ] (F : ℝ → ℝ)) (hF0 : F ≠ 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, 0 < g x) ∧
      (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) =ᵐ[γ] g := by
  have h0 : 0 < rexp (-t) := Real.exp_pos _
  have h1 : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  refine ⟨_, ?_, fun x => integral_ouKernel_mul_pos h0 h1 hF hF0 x,
    ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel ht F⟩
  simp_rw [← inner_ouKernelLp h0 h1]
  exact (continuous_ouKernelLp h0 h1).inner continuous_const

/-- **A growth bound for the Hermite polynomials** from Mehler's formula: for `0 < r < 1`,
`r²ᵏ Heₖ(x)²/k! ≤ (1 − r⁴)^{−1/2} exp(r² x²/(1 + r²))`. -/
theorem pow_mul_aeval_hermite_sq_div_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k : ℕ) (x : ℝ) :
    r ^ (2 * k) * aeval x (hermite k) ^ 2 / k.factorial ≤
      (√(1 - r ^ 4))⁻¹ * rexp (r ^ 2 * x ^ 2 / (1 + r ^ 2)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have h := hasSum_hermite_mehler (r := r ^ 2) (by positivity) hr2 x x
  have hle := le_hasSum h k fun j _ => by
    rw [mul_assoc]
    exact div_nonneg (mul_nonneg (by positivity) (mul_self_nonneg _)) (by positivity)
  rw [← ouKernel, ouKernel_sq_diag hr2] at hle
  calc r ^ (2 * k) * aeval x (hermite k) ^ 2 / k.factorial
      = (r ^ 2) ^ k * aeval x (hermite k) * aeval x (hermite k) / k.factorial := by
        rw [← pow_mul]; ring
    _ ≤ _ := hle


/-- **A Cramér-type bound for the Hermite polynomials**: `Heₙ(x)² ≤ e √(n + 1) n! e^{x²/2}`, from
Mehler's formula at `r² = n/(n + 1)`; Cramér's inequality removes the factor `e √(n + 1)` up to a
constant. -/
theorem aeval_hermite_sq_le (n : ℕ) (x : ℝ) :
    aeval x (hermite n) ^ 2 ≤ rexp 1 * √((n : ℝ) + 1) * n.factorial * rexp (x ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [hermite_zero, map_one, one_pow, Nat.cast_zero, zero_add, Real.sqrt_one, mul_one,
      Nat.factorial_zero, Nat.cast_one]
    have h1 : 1 ≤ rexp 1 := Real.one_le_exp_iff.2 zero_le_one
    have h2 : 1 ≤ rexp (x ^ 2 / 2) := Real.one_le_exp_iff.2 (by positivity)
    nlinarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := n / (n + 1)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [div_lt_one (by positivity)]; linarith
  set r := √s
  have hr0 : 0 < r := Real.sqrt_pos.2 hs0
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hs0.le hs1
  have h := pow_mul_aeval_hermite_sq_div_le hr0 hr1 n x
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0.le
  rw [pow_mul, hr2, show r ^ 4 = s ^ 2 by rw [show 4 = 2 * 2 by rfl, pow_mul, hr2]] at h
  -- the three bounds
  have hA : (√(1 - s ^ 2))⁻¹ ≤ √((n : ℝ) + 1) := by
    have h1s : 0 < 1 - s ^ 2 := by nlinarith
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 h1s), ← Real.sqrt_mul (by positivity)]
    rw [Real.one_le_sqrt]
    have : ((n : ℝ) + 1) * (1 - s) = 1 := by simp only [s]; field_simp; ring
    nlinarith
  have hB : rexp (s * x ^ 2 / (1 + s)) ≤ rexp (x ^ 2 / 2) := by
    rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg x]
  have hC : 1 ≤ rexp 1 * s ^ n := by
    have h1 : 1 + 1 / (n : ℝ) ≤ rexp (1 / n) := by
      have := Real.add_one_le_exp (1 / (n : ℝ)); linarith
    have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ rexp 1 := by
      calc (1 + 1 / (n : ℝ)) ^ n ≤ rexp (1 / n) ^ n :=
            pow_le_pow_left₀ (by positivity) h1 n
        _ = rexp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    have h3 : (1 + 1 / (n : ℝ)) * s = 1 := by simp only [s]; field_simp
    have h4 : (1 + 1 / (n : ℝ)) ^ n * s ^ n = 1 := by rw [← mul_pow, h3, one_pow]
    nlinarith [pow_pos hs0 n]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hmain : s ^ n * aeval x (hermite n) ^ 2 ≤
      n.factorial * (√((n : ℝ) + 1) * rexp (x ^ 2 / 2)) := by
    have := h.trans (mul_le_mul hA hB (Real.exp_pos _).le (Real.sqrt_nonneg _))
    rw [div_le_iff₀ hfac] at this
    linarith
  calc aeval x (hermite n) ^ 2 ≤ rexp 1 * s ^ n * aeval x (hermite n) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hC
    _ = rexp 1 * (s ^ n * aeval x (hermite n) ^ 2) := by ring
    _ ≤ rexp 1 * (n.factorial * (√((n : ℝ) + 1) * rexp (x ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = _ := by ring


/-- **A uniform bound for the Hermite functions**: `hₖ(y)² ≤ e √(k + 1) 2ᵏ k!`; with
`‖hₖ‖² = √π 2ᵏ k!`, the normalized functions satisfy `(hₖ/‖hₖ‖)² ≤ e √(k + 1)/√π`. -/
theorem hermiteFunction_sq_le (k : ℕ) (y : ℝ) :
    hermiteFunction k y ^ 2 ≤ rexp 1 * √((k : ℝ) + 1) * 2 ^ k * k.factorial := by
  have h := aeval_hermite_sq_le k (√2 * y)
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have e1 : hermiteFunction k y ^ 2 =
      2 ^ k * aeval (√2 * y) (hermite k) ^ 2 * rexp (-(y ^ 2)) := by
    rw [hermiteFunction, mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hsq, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have e2 : (√2 * y) ^ 2 / 2 = y ^ 2 := by rw [mul_pow, hsq]; ring
  rw [e1]
  rw [e2] at h
  have hexp : rexp (y ^ 2) * rexp (-(y ^ 2)) = 1 := by rw [← Real.exp_add]; simp
  calc 2 ^ k * aeval (√2 * y) (hermite k) ^ 2 * rexp (-(y ^ 2))
      ≤ 2 ^ k * (rexp 1 * √((k : ℝ) + 1) * k.factorial * rexp (y ^ 2)) * rexp (-(y ^ 2)) := by
        gcongr
    _ = rexp 1 * √((k : ℝ) + 1) * 2 ^ k * k.factorial * (rexp (y ^ 2) * rexp (-(y ^ 2))) := by ring
    _ = _ := by rw [hexp, mul_one]

/-- `∫ e^{c x} dγ = e^{c²/2}`. -/
theorem integral_exp_mul_gaussianReal (c : ℝ) : ∫ x, rexp (c * x) ∂γ = rexp (c ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) c
  simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  rw [← h]

/-- `x ↦ e^{c x}` lies in `L²(γ)`. -/
theorem memLp_exp_mul_gaussianReal (c : ℝ) : MemLp (fun x => rexp (c * x)) 2 γ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h : Integrable (fun x => rexp (2 * c * x)) γ := by
    have := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (2 * c)
    simpa using this
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [sq, ← Real.exp_add]; ring_nf


/-- **The Hermite coefficients of `e^{ax}`**: `∫ Heₙ(x) e^{ax} dγ(x) = aⁿ e^{a²/2}`, by Stroock's
formula, the derivatives `aᵏ e^{ax}` all lying in `L²(γ)`. -/
theorem integral_aeval_hermite_mul_exp (a : ℝ) (n : ℕ) :
    ∫ x, aeval x (hermite n) * rexp (a * x) ∂γ = a ^ n * rexp (a ^ 2 / 2) := by
  set F : ℕ → ℝ → ℝ := fun k x => a ^ k * rexp (a * x)
  have hd : ∀ k x, HasDerivAt (F k) (F (k + 1) x) x := fun k x => by
    have := (((hasDerivAt_id' x).const_mul a).exp).const_mul (a ^ k)
    exact this.congr_deriv (by simp only [F]; ring)
  have hm : ∀ k, MemLp (F k) 2 γ := fun k => (memLp_exp_mul_gaussianReal a).const_mul _
  have h := integral_aeval_hermite_mul_eq_integral_iterate hd hm 0 n
  simp only [F, pow_zero, one_mul, zero_add] at h
  rw [h, integral_const_mul, integral_exp_mul_gaussianReal]

/-- `∫ (e^{c x + d})^q dγ = e^{q d + q² c²/2}`. -/
theorem integral_exp_rpow_gaussianReal (c d q : ℝ) :
    ∫ x, |rexp (c * x + d)| ^ q ∂γ = rexp (q * d + q ^ 2 * c ^ 2 / 2) := by
  have e : ∀ x, |rexp (c * x + d)| ^ q = rexp (q * d) * rexp ((q * c) * x) := fun x => by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_const_mul, integral_exp_mul_gaussianReal, ← Real.exp_add]
  congr 1; ring

/-- `Pₜ eˣ = e^{e^{−t} x + (1 − e^{−2t})/2}` a.e. -/
theorem ornsteinUhlenbeckSemigroup_exp_ae_eq {t : ℝ} (ht : 0 < t) :
    (ornsteinUhlenbeckSemigroup t ((memLp_exp_mul_gaussianReal 1).toLp _) : ℝ → ℝ) =ᵐ[γ]
      fun x => rexp (rexp (-t) * x + (1 - rexp (-t) ^ 2) / 2) := by
  set r := rexp (-t)
  have h0 : 0 < r := Real.exp_pos _
  have h1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hb : 0 < 1 - r ^ 2 := by nlinarith
  have hb0 : (1 - r ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hb).ne'
  filter_upwards [ornsteinUhlenbeckSemigroup_ae_eq_integral_ouKernel ht
    ((memLp_exp_mul_gaussianReal 1).toLp _)] with x hx
  rw [hx]
  have h2 : ∫ v, ouKernel r x v * ((memLp_exp_mul_gaussianReal 1).toLp _ : ℝ → ℝ) v ∂γ =
      ∫ v, ouKernel r x v * rexp (1 * v) ∂γ := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_exp_mul_gaussianReal 1).coeFn_toLp] with v hv
    rw [hv]
  rw [h2, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h3 : ∀ v, gaussianPDFReal 0 1 v • (ouKernel r x v * rexp (1 * v)) =
      gaussianPDFReal (r * x) (1 - r ^ 2).toNNReal v • rexp (1 * v) := fun v => by
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, gaussianPDFReal_mul_ouKernel h0 h1]
  simp_rw [h3]
  rw [← integral_gaussianReal_eq_integral_smul hb0]
  have h4 := congrFun (mgf_fun_id_gaussianReal (μ := r * x) (v := (1 - r ^ 2).toNNReal)) 1
  simp only [mgf, Real.coe_toNNReal _ hb.le] at h4
  rw [h4]
  congr 1; ring

/-- **Nelson's time is sharp**: if `‖Pₜ f‖_q ≤ ‖f‖_p` for `f = eˣ`, `p, q ≥ 1`, `t > 0`, then
`q − 1 ≤ e^{2t} (p − 1)`. -/
theorem sub_one_le_exp_mul_sub_one {t : ℝ} (ht : 0 < t) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : (∫ x, |(ornsteinUhlenbeckSemigroup t ((memLp_exp_mul_gaussianReal 1).toLp _) : ℝ → ℝ) x| ^ q
      ∂γ) ^ (1 / q) ≤
      (∫ x, |((memLp_exp_mul_gaussianReal 1).toLp _ : ℝ → ℝ) x| ^ p ∂γ) ^ (1 / p)) :
    q - 1 ≤ rexp (2 * t) * (p - 1) := by
  set r := rexp (-t)
  have hL : ∫ x, |(ornsteinUhlenbeckSemigroup t ((memLp_exp_mul_gaussianReal 1).toLp _) : ℝ → ℝ) x| ^ q
      ∂γ = rexp (q * ((1 - r ^ 2) / 2) + q ^ 2 * r ^ 2 / 2) := by
    rw [← integral_exp_rpow_gaussianReal]
    refine integral_congr_ae ?_
    filter_upwards [ornsteinUhlenbeckSemigroup_exp_ae_eq ht] with x hx
    rw [hx]
  have hR : ∫ x, |((memLp_exp_mul_gaussianReal 1).toLp _ : ℝ → ℝ) x| ^ p ∂γ =
      rexp (p * 0 + p ^ 2 * 1 ^ 2 / 2) := by
    rw [← integral_exp_rpow_gaussianReal]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_exp_mul_gaussianReal 1).coeFn_toLp] with x hx
    rw [hx]; simp
  rw [hL, hR, ← Real.exp_mul, ← Real.exp_mul, Real.exp_le_exp] at h
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have h' : (1 - r ^ 2) / 2 + q * r ^ 2 / 2 ≤ p / 2 := by
    have e1 : (q * ((1 - r ^ 2) / 2) + q ^ 2 * r ^ 2 / 2) * (1 / q) =
        (1 - r ^ 2) / 2 + q * r ^ 2 / 2 := by field_simp
    have e2 : (p * 0 + p ^ 2 * 1 ^ 2 / 2) * (1 / p) = p / 2 := by field_simp; ring
    rw [e1, e2] at h; exact h
  have hr2 : r ^ 2 * rexp (2 * t) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  have he : 0 < rexp (2 * t) := Real.exp_pos _
  nlinarith

/-- A function with bounded derivative grows at most linearly. -/
theorem abs_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) {C : ℝ}
    (hC : ∀ x, |f' x| ≤ C) (z : ℝ) : |f z| ≤ |f 0| + C * |z| := by
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hC x) (Set.mem_univ 0) (Set.mem_univ z)
  simp only [Real.norm_eq_abs, sub_zero] at h
  have := abs_sub_abs_le_abs_sub (f z) (f 0)
  linarith

/-- `y ↦ f(a + b y)` is `γ`-integrable for `f` with bounded derivative. -/
theorem integrable_comp_affine_of_hasDerivAt_bound {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (a b : ℝ) : Integrable (fun y => f (a + b * y)) γ := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hx : Integrable (fun y : ℝ => y) γ := by
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  refine Integrable.mono' ((integrable_const (|f 0| + C * |a|)).add
    ((hx.abs.const_mul (C * |b|)))) (by fun_prop) (ae_of_all _ fun y => ?_)
  have h := abs_le_of_hasDerivAt_bound hd hC (a + b * y)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  rw [Real.norm_eq_abs]
  calc |f (a + b * y)| ≤ |f 0| + C * |a + b * y| := h
    _ ≤ |f 0| + C * (|a| + |b| * |y|) := by
        gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
    _ = |f 0| + C * |a| + C * |b| * |y| := by ring

/-- **The commutation relation `(Pₜ f)′ = e^{−t} Pₜ f′`**: for `f` differentiable with bounded
derivative, `x ↦ ∫ f(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)`, a representative of `Pₜ f`, has derivative
`e^{−t} ∫ f′(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)`, the same representative of `e^{−t} Pₜ f′`. -/
theorem hasDerivAt_integral_comp_ornsteinUhlenbeck {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (r b x : ℝ) :
    HasDerivAt (fun x => ∫ y, f (r * x + b * y) ∂γ) (r * ∫ y, f' (r * x + b * y) ∂γ) x := by
  have hf' : f' = deriv f := funext fun x => (hd x).deriv.symm
  have hm : Measurable f' := hf' ▸ measurable_deriv f
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := x)
    (F := fun x y => f (r * x + b * y)) (F' := fun x y => r * f' (r * x + b * y))
    (bound := fun _ => |r| * C) Filter.univ_mem
    (Eventually.of_forall fun x' => (integrable_comp_affine_of_hasDerivAt_bound hd hC _ _).1)
    (integrable_comp_affine_of_hasDerivAt_bound hd hC _ _)
    ((hm.comp (by fun_prop)).const_mul r).aestronglyMeasurable
    (ae_of_all _ fun y x' _ => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
    (integrable_const _)
    (ae_of_all _ fun y x' _ => by
      have := (hd (r * x' + b * y)).comp x' (((hasDerivAt_id x').const_mul r).add_const (b * y))
      simp only [mul_one] at this
      rwa [mul_comm (f' _) r] at this)
  rw [integral_const_mul] at h
  exact h.2

/-- Mehler's formula for the class of a function: `Pₜ [f] (x) = ∫ f(e^{−t} x + √(1 − e^{−2t}) y)
dγ(y)` a.e., `f ∈ L²(γ)`. -/
theorem ornsteinUhlenbeckSemigroup_toLp_ae_eq {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : MemLp f 2 γ) :
    (ornsteinUhlenbeckSemigroup t (hf.toLp f) : ℝ → ℝ) =ᵐ[γ]
      fun x => ∫ y, f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ := by
  set a := rexp (-t)
  set b := √(1 - rexp (-(2 * t)))
  have ha2 : a ^ 2 = rexp (-(2 * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb2 : b ^ 2 = 1 - rexp (-(2 * t)) :=
    Real.sq_sqrt (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2]; ring
  set φ : ℝ × ℝ → ℝ := fun q => a * q.1 + b * q.2
  have hφ : Measurable φ := by fun_prop
  have h' : ∀ᵐ z ∂(((γ).prod γ).map φ), (hf.toLp f : ℝ → ℝ) z = f z := by
    rw [map_prod_gaussianReal hab]; exact hf.coeFn_toLp
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hφ.aemeasurable h')
  filter_upwards [ornsteinUhlenbeckSemigroup_ae_eq_integral ht (hf.toLp f), h2] with x hx hx2
  rw [hx]
  exact integral_congr_ae hx2

/-- **The commutation relation `(Pₜ f)′ = e^{−t} Pₜ f′`**, for `f` differentiable with bounded
derivative and `t > 0`: `Pₜ f` and `Pₜ f′` have representatives `g`, `g₁` with `g′ = e^{−t} g₁`
everywhere. -/
theorem exists_hasDerivAt_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t) {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (hf : MemLp f 2 γ)
    (hf' : MemLp f' 2 γ) :
    ∃ g g₁ : ℝ → ℝ, (∀ x, HasDerivAt g (rexp (-t) * g₁ x) x) ∧
      (ornsteinUhlenbeckSemigroup t (hf.toLp f) : ℝ → ℝ) =ᵐ[γ] g ∧
      (ornsteinUhlenbeckSemigroup t (hf'.toLp f') : ℝ → ℝ) =ᵐ[γ] g₁ :=
  ⟨_, _, fun x => hasDerivAt_integral_comp_ornsteinUhlenbeck hd hC _ _ x,
    ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf'⟩

/-- `(r ∫ f′(r x + b y) dγ)² ≤ r² ∫ f′(r x + b y)² dγ` for `f′` bounded and measurable. -/
theorem sq_mul_integral_comp_le {f' : ℝ → ℝ} (hm : Measurable f') {C : ℝ} (hC : ∀ x, |f' x| ≤ C)
    (r b x : ℝ) :
    (r * ∫ y, f' (r * x + b * y) ∂γ) ^ 2 ≤ r ^ 2 * ∫ y, f' (r * x + b * y) ^ 2 ∂γ := by
  have hX : MemLp (fun y => f' (r * x + b * y)) 2 γ :=
    MemLp.of_bound (hm.comp (by fun_prop)).aestronglyMeasurable C
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC _)
  have hv := variance_nonneg (fun y => f' (r * x + b * y)) γ
  rw [variance_eq_sub hX] at hv
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
  simp only [Pi.pow_apply] at hv
  linarith

/-- **The Bakry–Émery gradient bound and the contraction of Lipschitz constants**: for `f`
differentiable with `|f′| ≤ C` and `t > 0`, `Pₜ f` and `Pₜ(f′²)` have representatives `g`, `G` with
`g′(x)² ≤ e^{−2t} G(x)` and `|g′(x)| ≤ e^{−t} C` everywhere. -/
theorem exists_sq_deriv_le_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t) {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (hf : MemLp f 2 γ)
    (hf2 : MemLp (fun x => f' x ^ 2) 2 γ) :
    ∃ g G : ℝ → ℝ, (ornsteinUhlenbeckSemigroup t (hf.toLp f) : ℝ → ℝ) =ᵐ[γ] g ∧
      (ornsteinUhlenbeckSemigroup t (hf2.toLp _) : ℝ → ℝ) =ᵐ[γ] G ∧
      ∀ x, ∃ d, HasDerivAt g d x ∧ d ^ 2 ≤ rexp (-(2 * t)) * G x ∧ |d| ≤ rexp (-t) * C := by
  have hm : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  refine ⟨_, _, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf2,
    fun x => ⟨_, hasDerivAt_integral_comp_ornsteinUhlenbeck hd hC _ _ x, ?_, ?_⟩⟩
  · have h := sq_mul_integral_comp_le hm hC (rexp (-t)) (√(1 - rexp (-(2 * t)))) x
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -t = -(2 * t) by push_cast; ring] at h
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ y, |f' (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)| ∂γ ≤ ∫ _, C ∂γ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun y => hC _)
      _ = C := by simp

/-- `y ↦ f(a + b y)` lies in `L²(γ)` for `f` with bounded derivative. -/
theorem memLp_comp_affine_of_hasDerivAt_bound {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (a b : ℝ) : MemLp (fun y => f (a + b * y)) 2 γ := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hx : MemLp (fun y : ℝ => y) 2 γ := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    exact this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine MemLp.of_le ((memLp_const (|f 0| + C * |a|)).add ((hx.norm).const_mul (C * |b|)))
    (by fun_prop) (ae_of_all _ fun y => ?_)
  have h := abs_le_of_hasDerivAt_bound hd hC (a + b * y)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |f 0| + C * |a| + C * |b| * |y|)]
  calc |f (a + b * y)| ≤ |f 0| + C * |a + b * y| := h
    _ ≤ |f 0| + C * (|a| + |b| * |y|) := by
        gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
    _ = |f 0| + C * |a| + C * |b| * |y| := by ring

/-- **The local Poincaré inequality** `Pₜ(f²) − (Pₜ f)² ≤ (1 − e^{−2t}) Pₜ(f′²)`, pointwise for the
Mehler representatives, `f′` bounded: the Gaussian Poincaré inequality for `y ↦ f(r x + b y)`. -/
theorem integral_sq_sub_sq_integral_comp_le {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (r b x : ℝ) :
    ∫ y, f (r * x + b * y) ^ 2 ∂γ - (∫ y, f (r * x + b * y) ∂γ) ^ 2 ≤
      b ^ 2 * ∫ y, f' (r * x + b * y) ^ 2 ∂γ := by
  have hm : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hd' : ∀ y, HasDerivAt (fun y => f (r * x + b * y)) (b * f' (r * x + b * y)) y := fun y => by
    have := (hd (r * x + b * y)).comp y (((hasDerivAt_id y).const_mul b).const_add (r * x))
    simp only [mul_one] at this
    rwa [mul_comm (f' _) b] at this
  have hg' : MemLp (fun y => b * f' (r * x + b * y)) 2 γ :=
    MemLp.of_bound ((hm.comp (by fun_prop)).const_mul b).aestronglyMeasurable (|b| * C)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
  have h := integral_sq_sub_sq_integral_le_integral_deriv_sq hd'
    (memLp_comp_affine_of_hasDerivAt_bound hd hC _ _) hg'
  simp_rw [mul_pow] at h
  rwa [integral_const_mul] at h

/-- **The local Poincaré inequality for `Pₜ`**: for `f` differentiable with bounded derivative and
`t > 0`, the Mehler representatives of `Pₜ f`, `Pₜ(f²)` and `Pₜ(f′²)` satisfy
`Pₜ(f²) − (Pₜ f)² ≤ (1 − e^{−2t}) Pₜ(f′²)` everywhere. -/
theorem exists_local_poincare_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t) {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (hf : MemLp f 2 γ)
    (hf₂ : MemLp (fun x => f x ^ 2) 2 γ) (hf'₂ : MemLp (fun x => f' x ^ 2) 2 γ) :
    ∃ g g₂ G : ℝ → ℝ, (ornsteinUhlenbeckSemigroup t (hf.toLp f) : ℝ → ℝ) =ᵐ[γ] g ∧
      (ornsteinUhlenbeckSemigroup t (hf₂.toLp _) : ℝ → ℝ) =ᵐ[γ] g₂ ∧
      (ornsteinUhlenbeckSemigroup t (hf'₂.toLp _) : ℝ → ℝ) =ᵐ[γ] G ∧
      ∀ x, g₂ x - g x ^ 2 ≤ (1 - rexp (-(2 * t))) * G x := by
  refine ⟨_, _, _, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf₂,
    ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf'₂, fun x => ?_⟩
  have h := integral_sq_sub_sq_integral_comp_le hd hC (rexp (-t)) (√(1 - rexp (-(2 * t)))) x
  rwa [Real.sq_sqrt (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith)] at h

/-- `⟪[f], [g]⟫ = ∫ f g dγ` in `L²(γ)`. -/
theorem inner_toLp_gaussianReal {f g : ℝ → ℝ} (hf : MemLp f 2 γ) (hg : MemLp g 2 γ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂γ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  simp

/-- **Cauchy–Schwarz against `x`**: `(∫ x h dγ)² ≤ ∫ h² dγ − (∫ h dγ)²` for `h ∈ L²(γ)`. -/
theorem sq_integral_id_mul_le {h : ℝ → ℝ} (hh : MemLp h 2 γ) :
    (∫ x, x * h x ∂γ) ^ 2 ≤ ∫ x, h x ^ 2 ∂γ - (∫ x, h x ∂γ) ^ 2 := by
  have hy : MemLp (fun x : ℝ => x) 2 γ := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 γ := memLp_const 1
  set H := hh.toLp h
  set Y := hy.toLp _
  set O := h1.toLp _
  have eYH : inner ℝ Y H = ∫ x, x * h x ∂γ := inner_toLp_gaussianReal hy hh
  have eOH : inner ℝ O H = ∫ x, h x ∂γ := by
    rw [inner_toLp_gaussianReal h1 hh]; simp
  have eHH : inner ℝ H H = ∫ x, h x ^ 2 ∂γ := by
    rw [inner_toLp_gaussianReal hh hh]; congr 1; funext x; ring
  have eYO : inner ℝ Y O = 0 := by
    rw [inner_toLp_gaussianReal hy h1]; simp
  have eYY : inner ℝ Y Y = 1 := by
    rw [inner_toLp_gaussianReal hy hy]
    have h := integral_aeval_hermite_mul_aeval_hermite_gaussianReal 1 1
    simpa [hermite_one] using h
  have eOO : inner ℝ O O = 1 := by
    rw [inner_toLp_gaussianReal h1 h1]; simp
  set c := ∫ x, x * h x ∂γ
  set m := ∫ x, h x ∂γ
  have h0 := real_inner_self_nonneg (x := H - m • O - c • Y)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at h0
  have eOY : inner ℝ O Y = 0 := by rw [real_inner_comm]; exact eYO
  have eHO : inner ℝ H O = m := by rw [real_inner_comm]; exact eOH
  have eHY : inner ℝ H Y = c := by rw [real_inner_comm]; exact eYH
  simp only [eOO, eOY, eYY, eYO, eHO, eHY, eOH, eYH, eHH] at h0
  nlinarith

/-- `b² (∫ f′(r x + b y) dγ)² ≤ ∫ f(r x + b y)² dγ − (∫ f(r x + b y) dγ)²`, `f′` bounded: Gaussian
integration by parts `∫ y h dγ = ∫ h′ dγ` and Cauchy–Schwarz against `y`. -/
theorem sq_mul_sq_integral_comp_le {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (r b x : ℝ) :
    b ^ 2 * (∫ y, f' (r * x + b * y) ∂γ) ^ 2 ≤
      ∫ y, f (r * x + b * y) ^ 2 ∂γ - (∫ y, f (r * x + b * y) ∂γ) ^ 2 := by
  have hm : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hd' : ∀ y, HasDerivAt (fun y => f (r * x + b * y)) (b * f' (r * x + b * y)) y := fun y => by
    have := (hd (r * x + b * y)).comp y (((hasDerivAt_id y).const_mul b).const_add (r * x))
    simp only [mul_one] at this
    rwa [mul_comm (f' _) b] at this
  have hh := memLp_comp_affine_of_hasDerivAt_bound hd hC (r * x) b
  have hg' : MemLp (fun y => b * f' (r * x + b * y)) 2 γ :=
    MemLp.of_bound ((hm.comp (by fun_prop)).const_mul b).aestronglyMeasurable (|b| * C)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
  have ibp := integral_aeval_hermite_mul_deriv hd' hh hg' 0
  simp only [hermite_zero, hermite_one, zero_add, map_one, one_mul, aeval_X] at ibp
  rw [integral_const_mul] at ibp
  have h := sq_integral_id_mul_le hh
  rw [← ibp, mul_pow] at h
  exact h

/-- **The reverse local Poincaré inequality for `Pₜ`**: for `f` differentiable with bounded
derivative and `t > 0`, the Mehler representatives satisfy
`(1 − e^{−2t}) |(Pₜ f)′|² ≤ e^{−2t} (Pₜ(f²) − (Pₜ f)²)` everywhere. -/
theorem exists_reverse_local_poincare_ornsteinUhlenbeckSemigroup {t : ℝ} (ht : 0 < t)
    {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C)
    (hf : MemLp f 2 γ) (hf₂ : MemLp (fun x => f x ^ 2) 2 γ) :
    ∃ g g₂ : ℝ → ℝ, (ornsteinUhlenbeckSemigroup t (hf.toLp f) : ℝ → ℝ) =ᵐ[γ] g ∧
      (ornsteinUhlenbeckSemigroup t (hf₂.toLp _) : ℝ → ℝ) =ᵐ[γ] g₂ ∧
      ∀ x, ∃ d, HasDerivAt g d x ∧
        (1 - rexp (-(2 * t))) * d ^ 2 ≤ rexp (-(2 * t)) * (g₂ x - g x ^ 2) := by
  refine ⟨_, _, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf₂,
    fun x => ⟨_, hasDerivAt_integral_comp_ornsteinUhlenbeck hd hC _ _ x, ?_⟩⟩
  have h := sq_mul_sq_integral_comp_le hd hC (rexp (-t)) (√(1 - rexp (-(2 * t)))) x
  rw [Real.sq_sqrt (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith)] at h
  have hr : rexp (-t) ^ 2 = rexp (-(2 * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow, hr]
  have he := Real.exp_pos (-(2 * t))
  nlinarith

/-- `γ` charges every half-line `(a, ∞)`. -/
theorem gaussianReal_Ioi_pos (a : ℝ) : 0 < γ (Set.Ioi a) := by
  have h := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal))
  rw [pos_iff_ne_zero]
  intro h0
  have := h h0
  rw [Real.volume_Ioi] at this
  exact ENNReal.top_ne_zero this

/-- **`Pₜ` does not map `L²(γ)` into `L^∞`**: for `t > 0`, `Pₜ eˣ` is not essentially bounded, unlike
`e^{−tH}` (`Analysis/Gaussian/OscillatorUltracontractive.lean`). -/
theorem eLpNorm_top_ornsteinUhlenbeckSemigroup_exp {t : ℝ} (ht : 0 < t) :
    eLpNorm (ornsteinUhlenbeckSemigroup t ((memLp_exp_mul_gaussianReal 1).toLp _) : ℝ → ℝ) ∞ γ = ∞ := by
  set r := rexp (-t)
  have hr : 0 < r := Real.exp_pos _
  set c := (1 - r ^ 2) / 2
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNormEssSup_congr_ae (ornsteinUhlenbeckSemigroup_exp_ae_eq ht)]
  by_contra hne
  set M := eLpNormEssSup (fun x => rexp (r * x + c)) γ
  have hM := ae_le_eLpNormEssSup (μ := γ) (f := fun x => rexp (r * x + c))
  -- choose `a` with `e^{r a + c} > M`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, M.toReal < rexp (r * a + c) := by
    refine ⟨(Real.log (M.toReal + 1) - c) / r, ?_⟩
    rw [mul_div_cancel₀ _ hr.ne', sub_add_cancel, Real.exp_log (by positivity)]
    linarith
  have hpos := gaussianReal_Ioi_pos a
  have hzero : γ (Set.Ioi a) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hM] with x hx hxa
    have h1 : rexp (r * a + c) < rexp (r * x + c) :=
      Real.exp_lt_exp.2 (by have := mul_lt_mul_of_pos_left (Set.mem_Ioi.1 hxa) hr; linarith)
    have h2 : ‖rexp (r * x + c)‖ₑ ≤ M := hx
    rw [Real.enorm_eq_ofReal (Real.exp_pos _).le] at h2
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hne).1 h2
    linarith
  exact hpos.ne' hzero

end CliffordAnalysis
