/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.SolidGegenbauer
public import ClassicalAnalysis.Gegenbauer.GeneratingFunction
public import ClassicalAnalysis.PotentialTheory.SolidHarmonic

/-!
# The Kelvin ladder operator for the zonal harmonics

On a finite-dimensional real inner product space `E` of dimension `N` (the paper's `ℝⁿ⁺¹`,
`N = n + 1`), with `λ = (N − 2)/2`, `w = ⟨x, y⟩/(|x||y|)`, the zonal harmonics are raised from the
constant `1` by the Kelvin ladder operator `K⟨y, ∇ₓ⟩K` [ADW21, §2, pp. 8–11].

* `realKelvin`: the Kelvin inversion `K[f](x) = |x|^{2−N} f(x/|x|²)` of [ADW21, (1.4)] on real
  functions on `E` (the Clifford-free scalar counterpart of the Clifford-valued `kelvinTransform`
  of `CliffordAnalysis/Spherical/Kelvin.lean`; for real-valued `f` on `ℝⁿ⁺¹` the two agree);
  `K² = 1` off the origin (`realKelvin_realKelvin`) and (1.5): `K[p] = |x|^{2−N−2k} p` for `p`
  positively homogeneous of degree `k` (`realKelvin_of_homogeneous`).
* `kelvinLadder y f = K[⟨y, ∇⟩ K[f]]`, with `⟨y, ∇⟩ f(x) = Df(x) y` (`dirDeriv`).  Off the origin
  `(K⟨y, ∇⟩K)ᵏ = K⟨y, ∇⟩ᵏK` (`kelvinLadder_iterate`), and `⟨y, ∇⟩ᵏ F(x)` is the `k`-th derivative
  of `t ↦ F(x + ty)` at `0` (`dirDeriv_iterate_eq_iteratedDeriv`).
* **Lemma 2.1** (`kelvinLadder_one`): `(K⟨y, ∇ₓ⟩K)[1](x) = −(N − 2)⟨x, y⟩`, `x ≠ 0`.
* **Theorem 2.2** (`kelvinLadder_iterate_one`, `kelvinLadder_iterate_one_eq_solidZonal`):
  `(K⟨y, ∇ₓ⟩K)ᵏ[1](x) = (−1)ᵏ k! C_k^λ(w)(|x||y|)ᵏ = (−1)ᵏ k! λ/(λ + k) Z_k^λ(x, y)`, `x ≠ 0`,
  for every `N` (the zonal form for `λ ≠ 0`), and the raising step of its proof
  (`kelvinLadder_solidGegenbauer`).  The proof here does not follow the paper's induction with
  (1.7)–(1.9): `⟨y, ∇⟩ᵏ |x'|^{−2λ}` is the `k`-th derivative at `0` of
  `t ↦ |x' + ty|^{−2λ} = |x'|^{−2λ}(1 − 2t₀(st) + (st)²)^{−λ}`, `s = |y|/|x'|`, `t₀ = −w`, read off
  the Gegenbauer generating function (`iteratedDeriv_norm_add_smul_sq_rpow`).
* **Corollary 2.4** (`hasSum_kelvinLadder_iterate_one`, `kelvinTranslate_one`,
  `hasSum_solidGegenbauer_kelvinTranslate`): `exp(−K⟨y, ∇ₓ⟩K)[1] = (K exp(−⟨y, ∇ₓ⟩) K)[1]
  = ∑_k C_k^λ(w)(|x||y|)ᵏ = (1 − 2⟨x, y⟩ + |x|²|y|²)^{−λ}` for `x ≠ 0`, `|x||y| < 1`, with
  `exp(−⟨y, ∇ₓ⟩)` the translation by `−y` (`kelvinTranslate`); (2.3) in solid form
  (`hasSum_solidGegenbauer`).
* **Corollary 2.5** (`twoPointPoissonKernel_eq_kelvinTranslate`): the Poisson kernel
  `P(x, y) = (1 + (r/λ)∂_r)(K exp(−⟨y, ∇ₓ⟩) K)[1](x)`, `r∂_r` the Euler operator in `y`; the
  computation of its proof (`gegenbauerGenerating_add_mul_deriv`) and `P = ∑_k Z_k^λ`, which
  [ADW21, p. 11] quotes from Axler–Bourdon–Ramey, *Harmonic Function Theory*, Theorem 5.33
  (`hasSum_solidZonal_twoPointPoissonKernel`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped Nat ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The Kelvin inversion -/

/-- **The Kelvin inversion** of [ADW21, (1.4), p. 5] on real functions on `E`, `N = dim E`:
`K[f](x) = |x|^{2−N} f(x/|x|²)` (the paper's `|x|^{1−n}` with `N = n + 1`). -/
def realKelvin (f : E → ℝ) (x : E) : ℝ :=
  ‖x‖ ^ ((2 : ℝ) - Module.finrank ℝ E) * f ((‖x‖ ^ 2)⁻¹ • x)

/-- The norm of the inverted point, `|x/|x|²| = |x|⁻¹`. -/
theorem norm_inv_sq_smul (x : E) : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
  rw [norm_smul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne ‖x‖ 0 with h | h
  · simp [h]
  · field_simp

theorem inv_sq_smul_ne_zero {x : E} (hx : x ≠ 0) : (‖x‖ ^ 2)⁻¹ • x ≠ 0 :=
  smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))) hx

/-- The inversion `x ↦ x/|x|²` is an involution (also at `0`, with Lean's `0⁻¹ = 0`). -/
theorem inv_sq_smul_inv_sq_smul (x : E) :
    (‖(‖x‖ ^ 2)⁻¹ • x‖ ^ 2)⁻¹ • ((‖x‖ ^ 2)⁻¹ • x) = x := by
  rw [norm_inv_sq_smul, smul_smul]
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [inv_pow, inv_inv, mul_inv_cancel₀ (by positivity), one_smul]

/-- **`K² = 1`** [ADW21, p. 5] off the origin. -/
theorem realKelvin_realKelvin (f : E → ℝ) {x : E} (hx : x ≠ 0) :
    realKelvin (realKelvin f) x = f x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [realKelvin]
  rw [inv_sq_smul_inv_sq_smul, norm_inv_sq_smul, Real.inv_rpow hn.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hn _).ne', one_mul]

/-- **The Kelvin inversion of a homogeneous function** [ADW21, (1.5), p. 5]: for `p` positively
homogeneous of degree `k`, `K[p](x) = |x|^{2−N−2k} p(x)`, `x ≠ 0`. -/
theorem realKelvin_of_homogeneous {p : E → ℝ} {k : ℝ}
    (hp : ∀ t : ℝ, 0 < t → ∀ z, p (t • z) = t ^ k * p z) {x : E} (hx : x ≠ 0) :
    realKelvin p x = ‖x‖ ^ ((2 : ℝ) - Module.finrank ℝ E - 2 * k) * p x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [realKelvin, hp _ (by positivity) x, ← mul_assoc]
  congr 1
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn.le,
    ← Real.rpow_neg hn.le, ← Real.rpow_add hn]
  congr 1

omit [InnerProductSpace ℝ E] in
/-- `|u|^p = (|u|²)^{p/2}`. -/
theorem norm_rpow_eq_sq_rpow (u : E) (p : ℝ) : ‖u‖ ^ p = (‖u‖ ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

/-- `K[1](x) = (|x|²)^{−λ}`, `λ = (N − 2)/2`. -/
theorem realKelvin_one :
    realKelvin (fun _ : E => (1 : ℝ)) =
      fun u => (‖u‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) := by
  funext u
  rw [realKelvin, mul_one, norm_rpow_eq_sq_rpow]
  congr 1
  ring

/-! ## Directional derivatives along a line -/

/-- **`⟨y, ∇⟩ᵏ F(x)` is the `k`-th derivative of `t ↦ F(x + ty)` at `0`**, for `F` smooth on an
open set containing `x`. -/
theorem dirDeriv_iterate_eq_iteratedDeriv {U : Set E} (hU : IsOpen U) (y : E) :
    ∀ (k : ℕ) {F : E → ℝ}, ContDiffOn ℝ ∞ F U → ∀ x ∈ U,
      (dirDeriv y)^[k] F x = iteratedDeriv k (fun t : ℝ => F (x + t • y)) 0
  | 0, F, _, x, _ => by simp
  | k + 1, F, hF, x, hx => by
    rw [Function.iterate_succ_apply]
    have hDF : ContDiffOn ℝ ∞ (dirDeriv y F) U :=
      (hF.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    rw [dirDeriv_iterate_eq_iteratedDeriv hU y k hDF x hx, iteratedDeriv_succ']
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hc : Continuous fun t : ℝ => x + t • y := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)] with t ht
    have hd : DifferentiableAt ℝ F (x + t • y) :=
      (hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
    have hl : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x
    exact ((hd.hasFDerivAt.comp_hasDerivAt t hl).deriv).symm

/-- A power series `∑ aₖ tᵏ` converging to `f` on `|t| < ρ`, absolutely at `ρ`, gives the
derivatives of `f` at `0`: `f⁽ᵏ⁾(0) = k! aₖ`. -/
theorem iteratedDeriv_zero_eq_of_hasSum {f : ℝ → ℝ} {a : ℕ → ℝ} {ρ : NNReal}
    (hρ : 0 < ρ) (hs : Summable fun k => |a k| * (ρ : ℝ) ^ k)
    (hf : ∀ t : ℝ, |t| < ρ → HasSum (fun k => a k * t ^ k) (f t)) (k : ℕ) :
    iteratedDeriv k f 0 = k ! * a k := by
  have hp : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ρ :=
    { r_le := FormalMultilinearSeries.le_radius_of_summable_norm _ (hs.congr fun n => by
        rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs])
      r_pos := by exact_mod_cast hρ
      hasSum := fun {t} ht => by
        rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at ht
        have ht' : |t| < ρ := by
          have h := ENNReal.coe_lt_coe.mp ht
          rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs] at h
          exact h
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
        simpa [mul_comm] using hf t ht' }
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul 1 k]
  simp

/-- **The derivatives of `t ↦ |x + ty|^{−2μ}` at `0`** from the Gegenbauer generating function:
`k! |x|^{−2μ} (|y|/|x|)ᵏ C_k^μ(−⟨x, y⟩/(|x||y|))`. -/
theorem iteratedDeriv_norm_add_smul_sq_rpow (μ : ℝ) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => (‖x + t • y‖ ^ 2) ^ (-μ)) 0 =
      k ! * ((‖x‖ ^ 2) ^ (-μ) * ((‖y‖ / ‖x‖) ^ k *
        (gegenbauerPolynomial μ k).eval (-(inner ℝ x y / (‖x‖ * ‖y‖))))) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  set s := ‖y‖ / ‖x‖ with hs
  have hs0 : 0 < s := div_pos hyn hxn
  set t0 := -(inner ℝ x y / (‖x‖ * ‖y‖)) with ht0
  have ht0' : |t0| ≤ 1 := by
    rw [ht0, abs_neg]; exact abs_real_inner_div_norm_mul_norm_le_one x y
  set c := (‖x‖ ^ 2) ^ (-μ) with hc
  have hc0 : 0 ≤ c := by positivity
  set ρ : NNReal := ⟨1 / (3 * s), by positivity⟩
  have hρs : (ρ : ℝ) * s = 1 / 3 := by
    show 1 / (3 * s) * s = 1 / 3
    field_simp
  refine iteratedDeriv_zero_eq_of_hasSum (ρ := ρ)
    (a := fun n => c * (s ^ n * (gegenbauerPolynomial μ n).eval t0)) (by
      rw [← NNReal.coe_pos]; show 0 < 1 / (3 * s); positivity) ?_ ?_ k
  · have h3 := ((hasSum_gegenbauerPolynomial_eval_mul_pow μ t0 (1 / 3) (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      nlinarith [abs_nonneg t0])).summable.abs).mul_left c
    refine h3.congr fun n => ?_
    simp only [abs_mul, abs_pow, abs_of_nonneg hc0, abs_of_pos hs0,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [← hρs, mul_pow]
    ring
  · intro t ht
    have hst : |s * t| < 1 / 3 := by
      rw [abs_mul, abs_of_pos hs0, ← hρs]
      exact (mul_lt_mul_of_pos_left ht hs0).trans_eq (mul_comm _ _)
    have h := (hasSum_gegenbauerPolynomial_eval_mul_pow μ t0 (s * t) (by
      nlinarith [abs_nonneg t0, abs_nonneg (s * t)])).mul_left c
    have hq : ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 * (1 - 2 * t0 * (s * t) + (s * t) ^ 2) := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ht0, hs]
      field_simp
      ring
    have hq0 : 0 ≤ 1 - 2 * t0 * (s * t) + (s * t) ^ 2 := by
      have : 0 ≤ ‖x + t • y‖ ^ 2 := by positivity
      rw [hq] at this
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this
    convert h using 1
    · funext n
      rw [mul_pow]
      ring
    · rw [hq, Real.mul_rpow (by positivity) hq0, one_div, ← Real.rpow_neg hq0]

theorem realKelvin_apply (f : E → ℝ) (x : E) :
    realKelvin f x = ‖x‖ ^ ((2 : ℝ) - Module.finrank ℝ E) * f ((‖x‖ ^ 2)⁻¹ • x) := rfl

/-! ## The ladder operator -/

/-- **The ladder operator** `K⟨y, ∇ₓ⟩K` of [ADW21, §2, p. 9]: `L_y f = K[⟨y, ∇⟩ K[f]]`, with
`⟨y, ∇⟩ f(x) = Df(x) y` (`dirDeriv`). -/
def kelvinLadder (y : E) (f : E → ℝ) : E → ℝ :=
  realKelvin (dirDeriv y (realKelvin f))

/-- `K[f]` near a nonzero point depends only on `f` off the origin. -/
private theorem realKelvin_eventuallyEq {f g : E → ℝ} (h : ∀ z, z ≠ 0 → f z = g z) {u : E}
    (hu : u ≠ 0) : realKelvin f =ᶠ[𝓝 u] realKelvin g := by
  filter_upwards [isOpen_ne.mem_nhds hu] with v hv
  rw [realKelvin_apply, realKelvin_apply, h _ (inv_sq_smul_ne_zero hv)]

/-- The ladder operator off the origin depends only on the function off the origin. -/
theorem kelvinLadder_congr (y : E) {f g : E → ℝ} (h : ∀ z, z ≠ 0 → f z = g z) {x : E}
    (hx : x ≠ 0) : kelvinLadder y f x = kelvinLadder y g x := by
  simp only [kelvinLadder, realKelvin_apply, dirDeriv]
  rw [(realKelvin_eventuallyEq h (inv_sq_smul_ne_zero hx)).fderiv_eq]

/-- **`(K⟨y, ∇⟩K)ᵏ = K⟨y, ∇⟩ᵏK`** off the origin, from `K² = 1`. -/
theorem kelvinLadder_iterate (y : E) (f : E → ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    (kelvinLadder y)^[k] f x = realKelvin ((dirDeriv y)^[k] (realKelvin f)) x := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact (realKelvin_realKelvin f hx).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h : realKelvin ((kelvinLadder y)^[k] f) =ᶠ[𝓝 ((‖x‖ ^ 2)⁻¹ • x)]
        (dirDeriv y)^[k] (realKelvin f) := by
      filter_upwards [isOpen_ne.mem_nhds (inv_sq_smul_ne_zero hx)] with u hu
      rw [realKelvin_apply, ih (inv_sq_smul_ne_zero hu), ← realKelvin_apply,
        realKelvin_realKelvin _ hu]
    simp only [kelvinLadder, realKelvin_apply, dirDeriv]
    rw [h.fderiv_eq]

private theorem dirDeriv_zero_iterate_succ (F : E → ℝ) (k : ℕ) :
    (dirDeriv (0 : E))^[k + 1] F = 0 := by
  rw [Function.iterate_succ_apply']
  funext z
  simp [dirDeriv]

/-- **Theorem 2.2 of [ADW21, p. 9]**, Gegenbauer form: for `x ≠ 0` and every `y`, `k`,
`(K⟨y, ∇ₓ⟩K)ᵏ[1](x) = (−1)ᵏ k! C_k^λ(w) (|x||y|)ᵏ`, `λ = (N − 2)/2`, `N = dim E`. -/
theorem kelvinLadder_iterate_one {x : E} (hx : x ≠ 0) (y : E) (k : ℕ) :
    (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x =
      (-1) ^ k * k ! * solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y := by
  set μ := ((Module.finrank ℝ E : ℝ) - 2) / 2 with hμ
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rcases k with _ | k
  · simp [solidGegenbauer]
  rw [kelvinLadder_iterate y _ _ hx, realKelvin_one, realKelvin_apply]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [dirDeriv_zero_iterate_succ]
    simp [solidGegenbauer]
  set x' := (‖x‖ ^ 2)⁻¹ • x with hx'def
  have hx' : x' ≠ 0 := inv_sq_smul_ne_zero hx
  have hsm : ContDiffOn ℝ ∞ (fun u : E => (‖u‖ ^ 2) ^ (-μ)) {u | u ≠ 0} := fun u hu =>
    ((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by
      have : u ≠ 0 := hu; positivity)).contDiffWithinAt
  rw [dirDeriv_iterate_eq_iteratedDeriv isOpen_ne y (k + 1) hsm x' hx',
    iteratedDeriv_norm_add_smul_sq_rpow μ hx' hy, gegenbauerPolynomial_eval_neg,
    norm_inv_sq_smul]
  have hw : inner ℝ x' y / (‖x‖⁻¹ * ‖y‖) = inner ℝ x y / (‖x‖ * ‖y‖) := by
    rw [hx'def, inner_smul_left]
    simp only [RCLike.conj_to_real]
    field_simp
  have h1 : ‖x‖ ^ ((2 : ℝ) - Module.finrank ℝ E) * (‖x‖⁻¹ ^ 2) ^ (-μ) = 1 := by
    rw [norm_rpow_eq_sq_rpow, inv_pow, Real.inv_rpow (by positivity),
      show ((2 : ℝ) - Module.finrank ℝ E) / 2 = -μ by rw [hμ]; ring,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne']
  rw [hw, solidGegenbauer, div_inv_eq_mul, mul_comm ‖y‖ ‖x‖]
  linear_combination ((-1) ^ (k + 1) * ((k + 1) ! : ℝ) *
    (gegenbauerPolynomial μ (k + 1)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
      (‖x‖ * ‖y‖) ^ (k + 1)) * h1

private theorem lambda_ne_zero (hN : Module.finrank ℝ E ≠ 2) :
    ((Module.finrank ℝ E : ℝ) - 2) / 2 ≠ 0 := by
  intro h
  have h2 : (Module.finrank ℝ E : ℝ) = 2 := by linarith
  exact hN (by exact_mod_cast h2)

/-- `λ + k ≠ 0` for `λ = (N − 2)/2 ≠ 0`, `N ≥ 1`. -/
private theorem add_natCast_ne_zero [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0)
    (hN : Module.finrank ℝ E ≠ 2) (k : ℕ) :
    ((Module.finrank ℝ E : ℝ) - 2) / 2 + k ≠ 0 := by
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  have h1 : 0 < Module.finrank ℝ E := Module.finrank_pos
  intro h
  have h2 : (Module.finrank ℝ E : ℝ) + 2 * k = 2 := by linarith
  have h3 : Module.finrank ℝ E + 2 * k = 2 := by exact_mod_cast h2
  omega

/-- **Theorem 2.2 of [ADW21, p. 9]**, zonal form: for `x ≠ 0`, `λ = (N − 2)/2 ≠ 0`,
`(K⟨y, ∇ₓ⟩K)ᵏ[1](x) = (−1)ᵏ k! λ/(λ + k) Z_k^λ(x, y)`. -/
theorem kelvinLadder_iterate_one_eq_solidZonal [FiniteDimensional ℝ E]
    (hN : Module.finrank ℝ E ≠ 2) {x : E} (hx : x ≠ 0) (y : E) (k : ℕ) :
    (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x =
      (-1) ^ k * k ! * ((((Module.finrank ℝ E : ℝ) - 2) / 2) /
        ((((Module.finrank ℝ E : ℝ) - 2) / 2) + k)) *
        solidZonal (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y := by
  rw [kelvinLadder_iterate_one hx, solidZonal]
  have h1 := add_natCast_ne_zero hx hN k
  have h2 := lambda_ne_zero (E := E) hN
  set μ := ((Module.finrank ℝ E : ℝ) - 2) / 2
  have h3 : μ / (μ + k) * ((k + μ) / μ) = 1 := by
    rw [add_comm (k : ℝ) μ]; field_simp
  linear_combination (-((-1 : ℝ) ^ k * k ! * solidGegenbauer μ k x y)) * h3

/-- **Lemma 2.1 of [ADW21, p. 9]**, the computation of its proof: `(K⟨y, ∇ₓ⟩K)[1](x) =
−(N − 2)⟨x, y⟩` (the paper's `−(n − 1)⟨x, y⟩`), `x ≠ 0`. -/
theorem kelvinLadder_one {x : E} (hx : x ≠ 0) (y : E) :
    kelvinLadder y (fun _ => (1 : ℝ)) x = -((Module.finrank ℝ E : ℝ) - 2) * inner ℝ x y := by
  have h := kelvinLadder_iterate_one hx y 1
  rw [Function.iterate_one] at h
  rw [h, solidGegenbauer_eq_weightedHomogenization]
  simp [weightedHomogenization]
  ring_nf

/-- **The raising step** in the proof of [ADW21, Theorem 2.2, p. 9]: for `x ≠ 0`,
`(K⟨y, ∇ₓ⟩K)[C_ℓ^λ(w)(|x||y|)^ℓ](x) = −(ℓ + 1) C_{ℓ+1}^λ(w)(|x||y|)^{ℓ+1}`, `λ = (N − 2)/2`. -/
theorem kelvinLadder_solidGegenbauer {x : E} (hx : x ≠ 0) (y : E) (ℓ : ℕ) :
    kelvinLadder y (fun z => solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) ℓ z y) x =
      -(ℓ + 1 : ℝ) * solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) (ℓ + 1) x y := by
  set μ := ((Module.finrank ℝ E : ℝ) - 2) / 2
  set c : ℝ := (-1) ^ ℓ / (ℓ ! : ℝ)
  have hf : ((ℓ ! : ℕ) : ℝ) ≠ 0 := by positivity
  have hsq : ((-1 : ℝ) ^ ℓ) * (-1) ^ ℓ = 1 := by rw [← mul_pow]; norm_num
  have hs : ∀ z : E, z ≠ 0 → solidGegenbauer μ ℓ z y =
      (c • (kelvinLadder y)^[ℓ] (fun _ => (1 : ℝ))) z := fun z hz => by
    rw [Pi.smul_apply, smul_eq_mul, kelvinLadder_iterate_one hz]
    simp only [c]
    field_simp
    linear_combination (-(solidGegenbauer μ ℓ z y)) * hsq
  have hlin : ∀ (a : ℝ) (f : E → ℝ), kelvinLadder y (a • f) = a • kelvinLadder y f := by
    intro a f
    have h1 : realKelvin (a • f) = a • realKelvin f := by
      funext z; simp only [realKelvin_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : ∀ g : E → ℝ, dirDeriv y (a • g) = a • dirDeriv y g := by
      intro g; funext z; simp [dirDeriv, fderiv_const_smul_field]
    funext z
    simp only [kelvinLadder, h1, h2, Pi.smul_apply, smul_eq_mul, realKelvin_apply]
    ring
  rw [kelvinLadder_congr y hs hx, hlin, Pi.smul_apply, smul_eq_mul,
    ← Function.iterate_succ_apply' (kelvinLadder y), kelvinLadder_iterate_one hx]
  simp only [Nat.succ_eq_add_one]
  have key : c * ((-1) ^ (ℓ + 1) * ((ℓ + 1 : ℕ) ! : ℝ)) = -(ℓ + 1) := by
    simp only [c]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    rw [show (-1 : ℝ) ^ ℓ / (ℓ ! : ℝ) * ((-1) ^ ℓ * -1 * ((ℓ + 1) * (ℓ ! : ℝ))) =
      ((-1) ^ ℓ * (-1) ^ ℓ) * (-(ℓ + 1)) * ((ℓ ! : ℝ) / ℓ !) by ring, hsq, div_self hf]
    ring
  linear_combination solidGegenbauer μ (ℓ + 1) x y * key

/-! ## The exponential of the ladder operator and the Poisson kernel -/

/-- `1 − 2⟨x, y⟩ + |x|²|y|² ≥ (1 − |x||y|)² ≥ 0`. -/
theorem one_sub_two_inner_add_nonneg (x y : E) :
    0 ≤ 1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  nlinarith [real_inner_le_norm x y, sq_nonneg (1 - ‖x‖ * ‖y‖)]

/-- **The generating function (2.3) of [ADW21, p. 11] in solid form**: for every real `μ` and
`|x||y| < 1`, `∑_k C_k^μ(w)(|x||y|)ᵏ = (1 − 2⟨x, y⟩ + |x|²|y|²)^{−μ}`. -/
theorem hasSum_solidGegenbauer (μ : ℝ) {x y : E} (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k => solidGegenbauer μ k x y)
      (1 / (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^ μ) := by
  have h := hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one μ
    (abs_real_inner_div_norm_mul_norm_le_one x y) (z := ‖x‖ * ‖y‖)
    (by rwa [abs_of_nonneg (by positivity)])
  convert h using 1
  · funext k; rfl
  · rw [mul_assoc 2, inner_div_mul_norm_mul_norm, mul_pow]

/-- **`(K exp(−⟨y, ∇ₓ⟩) K)[f]`** of [ADW21, (2.2), p. 10], with `exp(−⟨y, ∇ₓ⟩)` read, as in the
paper's proof, as the translation `g ↦ g(· − y)`: `x ↦ K[z ↦ K[f](z − y)](x)`. -/
def kelvinTranslate (y : E) (f : E → ℝ) : E → ℝ :=
  realKelvin (fun z => realKelvin f (z - y))

/-- `|x|²|x/|x|² − y|² = 1 − 2⟨x, y⟩ + |x|²|y|²`. -/
private theorem norm_sq_mul_norm_inv_sq_smul_sub_sq {x : E} (hx : x ≠ 0) (y : E) :
    ‖x‖ ^ 2 * ‖(‖x‖ ^ 2)⁻¹ • x - y‖ ^ 2 = 1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [norm_sub_sq_real, norm_inv_sq_smul, inner_smul_left]
  simp only [RCLike.conj_to_real]
  field_simp

/-- **The translation form of [ADW21, Corollary 2.4, p. 10]**: for `x ≠ 0`,
`(K exp(−⟨y, ∇ₓ⟩) K)[1](x) = (1 − 2⟨x, y⟩ + |x|²|y|²)^{−λ}`, `λ = (N − 2)/2`. -/
theorem kelvinTranslate_one {x : E} (hx : x ≠ 0) (y : E) :
    kelvinTranslate y (fun _ => (1 : ℝ)) x =
      1 / (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^
        (((Module.finrank ℝ E : ℝ) - 2) / 2) := by
  rw [kelvinTranslate, realKelvin_apply, realKelvin_one, norm_rpow_eq_sq_rpow,
    show ((2 : ℝ) - Module.finrank ℝ E) / 2 = -(((Module.finrank ℝ E : ℝ) - 2) / 2) by ring,
    ← Real.mul_rpow (by positivity) (by positivity), norm_sq_mul_norm_inv_sq_smul_sub_sq hx,
    one_div, ← Real.rpow_neg (one_sub_two_inner_add_nonneg x y)]

/-- **[ADW21, Corollary 2.4, p. 10]**, the series: for `x ≠ 0` and `|x||y| < 1`,
`exp(−K⟨y, ∇ₓ⟩K)[1](x) = ∑_k (−1)ᵏ/k! (K⟨y, ∇ₓ⟩K)ᵏ[1](x) = ∑_k C_k^λ(w)(|x||y|)ᵏ
= (1 − 2⟨x, y⟩ + |x|²|y|²)^{−λ}`.  The paper's hypothesis `1 − 2⟨x, y⟩ + |x|²|y|² ≠ 0` follows
from `|x||y| < 1` (`one_sub_two_inner_add_nonneg`). -/
theorem hasSum_kelvinLadder_iterate_one {x : E} (hx : x ≠ 0) {y : E} (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k : ℕ => (-1) ^ k / (k ! : ℝ) * (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x)
      (1 / (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^
        (((Module.finrank ℝ E : ℝ) - 2) / 2)) := by
  convert hasSum_solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) hxy using 1
  funext k
  rw [kelvinLadder_iterate_one hx]
  have hf : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  field_simp
  linear_combination (solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y) * this

/-- **[ADW21, Corollary 2.4, p. 10]**, the translation form of `(2.2)`: for `x ≠ 0` and
`|x||y| < 1`, `(K exp(−⟨y, ∇ₓ⟩) K)[1](x) = ∑_k C_k^λ(w)(|x||y|)ᵏ`. -/
theorem hasSum_solidGegenbauer_kelvinTranslate {x : E} (hx : x ≠ 0) {y : E}
    (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k => solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y)
      (kelvinTranslate y (fun _ => (1 : ℝ)) x) := by
  rw [kelvinTranslate_one hx]
  exact hasSum_solidGegenbauer _ hxy

/-- **The (extended) Poisson kernel** of `ℝᴺ` [ADW21, p. 11] (quoted from Axler–Bourdon–Ramey,
formula 6.21):
`P(x, y) = (1 − |x|²|y|²)/(1 − 2⟨x, y⟩ + |x|²|y|²)^{N/2}`. -/
def twoPointPoissonKernel (x y : E) : ℝ :=
  (1 - ‖x‖ ^ 2 * ‖y‖ ^ 2) /
    (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)

omit [InnerProductSpace ℝ E] in
/-- **`(1 + (r/λ)∂_r)(1 − 2rw + r²)^{−λ} = (1 − r²)/(1 − 2rw + r²)^{λ+1}`** [ADW21, proof of
Corollary 2.5, p. 11], for `λ ≠ 0`, `|w| ≤ 1` and `1 − 2rw + r² ≠ 0`. -/
theorem gegenbauerGenerating_add_mul_deriv {μ : ℝ} (hμ : μ ≠ 0) {w r : ℝ} (hw : |w| ≤ 1)
    (hr : 1 - 2 * r * w + r ^ 2 ≠ 0) :
    (1 - 2 * r * w + r ^ 2) ^ (-μ) +
        r / μ * deriv (fun s : ℝ => (1 - 2 * s * w + s ^ 2) ^ (-μ)) r =
      (1 - r ^ 2) / (1 - 2 * r * w + r ^ 2) ^ (μ + 1) := by
  have hpos : 0 < 1 - 2 * r * w + r ^ 2 := by
    have h1 : r * w ≤ |r| := by
      calc r * w ≤ |r * w| := le_abs_self _
        _ = |r| * |w| := abs_mul r w
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hw (abs_nonneg r)
        _ = |r| := mul_one _
    have h2 : 0 ≤ 1 - 2 * r * w + r ^ 2 := by nlinarith [sq_abs r, sq_nonneg (1 - |r|)]
    exact lt_of_le_of_ne h2 (Ne.symm hr)
  have hd : HasDerivAt (fun s : ℝ => 1 - 2 * s * w + s ^ 2) (-(2 * w) + 2 * r) r := by
    have := (((hasDerivAt_id r).const_mul (2 * w)).const_sub 1).add (hasDerivAt_pow 2 r)
    convert this using 1
    · funext s; simp; ring
    · simp
  rw [(hd.rpow_const (Or.inl hr)).deriv]
  set Q := 1 - 2 * r * w + r ^ 2
  have h1 : Q ^ (-μ) = Q ^ (-μ - 1) * Q := by
    rw [← Real.rpow_add_one hr]; ring_nf
  have h2 : Q ^ (μ + 1) = (Q ^ (-μ - 1))⁻¹ := by
    rw [← Real.rpow_neg hpos.le]; ring_nf
  rw [h1, h2, div_inv_eq_mul]
  field_simp
  ring

/-- **The Poisson kernel as the zonal series** [ADW21, p. 11] (quoting Axler–Bourdon–Ramey,
Theorem 5.33):
for `λ = (N − 2)/2 ≠ 0` and `|x||y| < 1`, `P(x, y) = ∑_k Z_k^λ(x, y)`. -/
theorem hasSum_solidZonal_twoPointPoissonKernel (hN : Module.finrank ℝ E ≠ 2) {x y : E}
    (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k => solidZonal (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y)
      (twoPointPoissonKernel x y) := by
  have hμ0 := lambda_ne_zero (E := E) hN
  set μ := ((Module.finrank ℝ E : ℝ) - 2) / 2 with hμ
  have h := (hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow μ
    (abs_real_inner_div_norm_mul_norm_le_one x y) (r := ‖x‖ * ‖y‖)
    (by rwa [abs_of_nonneg (by positivity)])).div_const μ
  convert h using 1
  · funext k
    rw [solidZonal, solidGegenbauer]
    field_simp
  · rw [twoPointPoissonKernel, mul_assoc 2, inner_div_mul_norm_mul_norm,
      show (Module.finrank ℝ E : ℝ) / 2 = μ + 1 by rw [hμ]; ring, mul_pow]
    field_simp

/-- **[ADW21, Corollary 2.5, p. 11]**: the Poisson kernel is
`P(x, y) = (1 + (r/λ)∂_r)(K exp(−⟨y, ∇ₓ⟩) K)[1](x)`, `r = |x||y|`, `λ = (N − 2)/2 ≠ 0`; at
fixed `w` the operator `r∂_r` is the Euler operator `d/dt|_{t=1}` of `y ↦ ty`.  For `x ≠ 0` and
`1 − 2⟨x, y⟩ + |x|²|y|² ≠ 0`. -/
theorem twoPointPoissonKernel_eq_kelvinTranslate (hN : Module.finrank ℝ E ≠ 2) {x y : E}
    (hx : x ≠ 0) (hQ : 1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2 ≠ 0) :
    twoPointPoissonKernel x y =
      kelvinTranslate y (fun _ => (1 : ℝ)) x +
        1 / (((Module.finrank ℝ E : ℝ) - 2) / 2) *
          deriv (fun t : ℝ => kelvinTranslate (t • y) (fun _ => (1 : ℝ)) x) 1 := by
  have hμ0 := lambda_ne_zero (E := E) hN
  set μ := ((Module.finrank ℝ E : ℝ) - 2) / 2 with hμ
  have hpos : 0 < 1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2 :=
    lt_of_le_of_ne (one_sub_two_inner_add_nonneg x y) (Ne.symm hQ)
  have hF : (fun t : ℝ => kelvinTranslate (t • y) (fun _ => (1 : ℝ)) x) =
      fun t => (1 - 2 * t * inner ℝ x y + t ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2)) ^ (-μ) := by
    funext t
    have h0 := one_sub_two_inner_add_nonneg x (t • y)
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h0
    rw [kelvinTranslate_one hx, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      one_div, ← Real.rpow_neg h0, hμ]
    ring_nf
  have hd : HasDerivAt (fun t : ℝ => 1 - 2 * t * inner ℝ x y + t ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2))
      (-(2 * inner ℝ x y) + 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2)) 1 := by
    have := (((hasDerivAt_id (1 : ℝ)).const_mul (2 * inner ℝ x y)).const_sub 1).add
      ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖x‖ ^ 2 * ‖y‖ ^ 2))
    convert this using 1
    · funext s; simp; ring
    · simp
  have hQ' : 1 - 2 * 1 * inner ℝ x y + 1 ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) ≠ 0 := by
    simpa [mul_assoc] using hQ
  rw [hF, (hd.rpow_const (Or.inl hQ')).deriv, kelvinTranslate_one hx, twoPointPoissonKernel]
  simp only [mul_one, one_pow, one_mul]
  set Q := 1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2 with hQdef
  have h1 : Q ^ (-μ) = Q ^ (-μ - 1) * Q := by
    rw [← Real.rpow_add_one hQ]; ring_nf
  have h2 : Q ^ ((Module.finrank ℝ E : ℝ) / 2) = (Q ^ (-μ - 1))⁻¹ := by
    rw [← Real.rpow_neg hpos.le]; congr 1; rw [hμ]; ring
  rw [one_div (Q ^ μ), ← Real.rpow_neg hpos.le, h1, h2, div_inv_eq_mul]
  field_simp
  linear_combination (-1 : ℝ) * hQdef

end ClassicalAnalysis
