/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PotentialChain
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import ClassicalAnalysis.SpecialFunctions.BinomialHypergeometric

/-!
# Closed forms of the potentials of the upper half space

The scalar potentials `A_k(x̲, x₀) = 𝓕⁻(σ_k e^{−2π|ξ|x₀})(x̲)` and the coordinates
`B_k⁽ʲ⁾(x̲, x₀) = 𝓕⁻(σ_k (iξⱼ/|ξ|) e^{−2π|ξ|x₀})(x̲)` of [BDeBDeS14]
(`ClassicalAnalysis/HalfSpace/PotentialChain.lean`), `σ_k = (−2π|ξ|)^{−k−1}`, in closed form, with
`c_m = Γ((m + 1)/2)/π^{(m+1)/2} = 2/σ_{m+1}` and `|x|² = x₀² + |x̲|²`:

* `chainKernelA`, `chainKernelB` — the functions; `chainKernelA_neg_one`, `chainKernelB_neg_one` —
  **`A_{−1} = P`, `B_{−1}⁽ʲ⁾ = −Q⁽ʲ⁾`**, the Poisson kernel and its conjugate;
  `hasDerivAt_chainKernelA`, `hasDerivAt_chainKernelB` — **`∂_{x₀}A_k = A_{k−1}`,
  `∂_{x₀}B_k = B_{k−1}`**;
* `downPoly` — the polynomials of `x₀` of [BDeBDeS14, §4.3], `p₀ = X` (`P₁`) or `p₀ = −1` (`Q₀`),
  `p_{n+1} = (X² + |x̲|²)p_n′ − (m + 2n + 1)X p_n`; `hasDerivAt_eval_mul_rpow` — the derivative
  of `p_n(x₀)|x|^{−(m+2n+1)}` is `p_{n+1}(x₀)|x|^{−(m+2n+3)}`;
  `chainKernelA_neg_eq`, `chainKernelB_neg_eq` — **`A_{−k} = c_m P_k(x₀, |x̲|²)/|x|^{m+2k−1}` and
  `B_{−k}⁽ʲ⁾ = c_m xⱼ Q_{k−1}(x₀, |x̲|²)/|x|^{m+2k−1}`**, by induction on `k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial
open scoped SchwartzMap FourierTransform InnerProductSpace

namespace ClassicalAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The scalar potentials -/

/-- **The scalar potential** `A_k(x̲, x₀) = 𝓕⁻(σ_k e^{−2π|ξ|x₀})(x̲)`. -/
def chainKernelA (k : ℤ) (q : 𝔼 × ℝ) : ℂ := halfSpaceExt (chainSymbol k) q

/-- **The `j`-th coordinate of the vector potential**,
`B_k⁽ʲ⁾(x̲, x₀) = 𝓕⁻(σ_k (iξⱼ/|ξ|) e^{−2π|ξ|x₀})(x̲)`. -/
def chainKernelB (k : ℤ) (j : Fin m) (q : 𝔼 × ℝ) : ℂ :=
  halfSpaceExt (fun ξ => chainSymbol k ξ * -rieszCoordSymbol j ξ) q

theorem isPowerSymbol_chainSymbol {k : ℤ} (hk : k + 1 < m) :
    IsPowerSymbol (chainSymbol (m := m) k) := by
  simpa using isPowerSymbol_chainA (m := m) hk (t := 0) le_rfl

theorem isPowerSymbol_chainSymbol_riesz {k : ℤ} (hk : k + 1 < m) (j : Fin m) :
    IsPowerSymbol fun ξ : 𝔼 => chainSymbol k ξ * -rieszCoordSymbol j ξ := by
  simpa using isPowerSymbol_chainB (m := m) hk (t := 0) le_rfl j

/-- **`A_{−1} = P`**, the Poisson kernel. -/
theorem chainKernelA_neg_one {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    chainKernelA (-1) (x, t) = (halfSpacePoisson m t x : ℂ) := by
  rw [← fourierInv_exp_neg_norm ht, chainKernelA, halfSpaceExt]
  refine congrArg (fun f : 𝔼 → ℂ => 𝓕⁻ f x) (funext fun ξ => ?_)
  simp [chainSymbol_neg_one]

/-- **`B_{−1}⁽ʲ⁾ = −Q⁽ʲ⁾`**, the conjugate Poisson kernel. -/
theorem chainKernelB_neg_one {t : ℝ} (ht : 0 < t) (j : Fin m) (x : 𝔼) :
    chainKernelB (-1) j (x, t) = -(halfSpaceConjPoisson m j t x : ℂ) := by
  have h : chainKernelB (-1) j (x, t) =
      halfSpaceExt (fun ξ : 𝔼 => (-1 : ℂ) • rieszCoordSymbol j ξ) (x, t) := by
    rw [chainKernelB]
    congr 1; funext ξ; simp [chainSymbol_neg_one]
  rw [h, halfSpaceExt_smul, ← fourierInv_rieszCoordSymbol_mul_expC j ht, halfSpaceExt,
    neg_one_smul]
  congr 1
  refine congrArg (fun f : 𝔼 → ℂ => 𝓕⁻ f x) (funext fun ξ => ?_)
  simp [expC, Complex.real_smul, mul_comm]

/-- **`∂_{x₀}A_k = A_{k−1}`** on `x₀ > 0`, `k + 1 < m`. -/
theorem hasDerivAt_chainKernelA (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 < t)
    (x : 𝔼) : HasDerivAt (fun s => chainKernelA k (x, s)) (chainKernelA (k - 1) (x, t)) t := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine (hasDerivAt_halfSpaceExt_snd (isPowerSymbol_chainSymbol hk).halfSpaceSymbol ht x
    ).congr_deriv (Real.fourierInv_congr_ae ?_ x)
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  simp only [smul_eq_mul, ← neg_two_pi_norm_mul_chainSymbol k hξ, Complex.ofReal_neg]

/-- **`∂_{x₀}B_k⁽ʲ⁾ = B_{k−1}⁽ʲ⁾`** on `x₀ > 0`, `k + 1 < m`. -/
theorem hasDerivAt_chainKernelB (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 < t)
    (j : Fin m) (x : 𝔼) :
    HasDerivAt (fun s => chainKernelB k j (x, s)) (chainKernelB (k - 1) j (x, t)) t := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine (hasDerivAt_halfSpaceExt_snd (isPowerSymbol_chainSymbol_riesz hk j).halfSpaceSymbol ht
    x).congr_deriv (Real.fourierInv_congr_ae ?_ x)
  filter_upwards [Measure.ae_ne volume 0] with ξ hξ
  simp only [smul_eq_mul, ← neg_two_pi_norm_mul_chainSymbol k hξ, mul_assoc, Complex.ofReal_neg]

/-! ## The downstream potentials in closed form -/

/-- **The polynomials of `x₀` of [BDeBDeS14, §4.3]**, `u = |x̲|²`: `p₀` given and
`p_{n+1} = (X² + u)p_n′ − (m + 2n + 1)X p_n`; `p₀ = X` gives `P_{n+1}`, `p₀ = −1` gives `Q_n`. -/
def downPoly (m : ℕ) (u : ℝ) (p₀ : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p₀
  | n + 1 => (X ^ 2 + C u) * derivative (downPoly m u p₀ n) -
      C ((m : ℝ) + 2 * n + 1) * X * downPoly m u p₀ n

/-- `d/dτ [p(τ)(τ² + u)^{−s/2}] = ((τ² + u)p′ − sτp)(τ)(τ² + u)^{−s/2−1}`. -/
theorem hasDerivAt_eval_mul_rpow (p : ℝ[X]) {u : ℝ} (s : ℝ) {t : ℝ} (htu : 0 < t ^ 2 + u) :
    HasDerivAt (fun τ => p.eval τ * (τ ^ 2 + u) ^ (-s / 2))
      (((X ^ 2 + C u) * derivative p - C s * X * p).eval t * (t ^ 2 + u) ^ (-s / 2 - 1)) t := by
  have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2 + u) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const u
  have h2 := (h1.rpow_const (p := -s / 2) (Or.inl htu.ne'))
  convert (p.hasDerivAt t).mul h2 using 1
  have he : (t ^ 2 + u) ^ (-s / 2) = (t ^ 2 + u) * (t ^ 2 + u) ^ (-s / 2 - 1) := by
    conv_lhs => rw [show -s / 2 = 1 + (-s / 2 - 1) by ring, Real.rpow_add htu, Real.rpow_one]
  simp only [eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  rw [he]
  ring

/-- `c_m = Γ((m + 1)/2)/π^{(m+1)/2} = 2/σ_{m+1}`, the constant of the Poisson kernel. -/
abbrev poissonConst (m : ℕ) : ℝ := Real.Gamma (((m : ℝ) + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2)

/-- **`A_{−(n+1)} = c_m P_{n+1}(x₀, |x̲|²)/|x|^{m+2n+1}`**, by induction from `A_{−1} = P`. -/
theorem chainKernelA_neg_eq (hm : 0 < m) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    chainKernelA (-((n : ℤ) + 1)) (x, t) = ((poissonConst m *
      (downPoly m (‖x‖ ^ 2) X n).eval t * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2) : ℝ) : ℂ) := by
  induction n generalizing t with
  | zero =>
    rw [show -(((0 : ℕ) : ℤ) + 1) = -1 by simp, chainKernelA_neg_one ht,
      halfSpacePoisson_eq_rpow, show -((m : ℝ) + 2 * ((0 : ℕ) : ℝ) + 1) / 2 = -(((m : ℝ) + 1) / 2) by
        push_cast; ring]
    simp [downPoly]
  | succ n ih =>
    have hk : -((n : ℤ) + 1) + 1 < m := by omega
    have htu : ∀ τ : ℝ, 0 < τ → 0 < τ ^ 2 + ‖x‖ ^ 2 := fun τ hτ => by positivity
    have hA := hasDerivAt_chainKernelA hm hk ht x
    have hE := ((hasDerivAt_eval_mul_rpow (downPoly m (‖x‖ ^ 2) X n)
      ((m : ℝ) + 2 * n + 1) (htu t ht)).const_mul (poissonConst m)).ofReal_comp
    have heq : (fun s => chainKernelA (-((n : ℤ) + 1)) (x, s)) =ᶠ[𝓝 t] fun s =>
        ((poissonConst m * ((downPoly m (‖x‖ ^ 2) X n).eval s *
          (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2)) : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [ih hs, mul_assoc]
    have h := (hA.congr_of_eventuallyEq heq.symm).unique hE
    rw [show -(((n + 1 : ℕ) : ℤ) + 1) = -((n : ℤ) + 1) - 1 by push_cast; ring, h]
    simp only [downPoly]
    congr 1
    rw [show -((m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) + 1) / 2 = -((m : ℝ) + 2 * n + 1) / 2 - 1 by
      push_cast; ring]
    ring

/-- **`B_{−(n+1)}⁽ʲ⁾ = c_m xⱼ Q_n(x₀, |x̲|²)/|x|^{m+2n+1}`**, by induction from `B_{−1} = −Q`. -/
theorem chainKernelB_neg_eq (hm : 0 < m) (n : ℕ) {t : ℝ} (ht : 0 < t) (j : Fin m) (x : 𝔼) :
    chainKernelB (-((n : ℤ) + 1)) j (x, t) = ((poissonConst m * x j *
      (downPoly m (‖x‖ ^ 2) (C (-1)) n).eval t *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2) : ℝ) : ℂ) := by
  induction n generalizing t with
  | zero =>
    rw [show -(((0 : ℕ) : ℤ) + 1) = -1 by simp, chainKernelB_neg_one ht,
      halfSpaceConjPoisson_eq_rpow, show -((m : ℝ) + 2 * ((0 : ℕ) : ℝ) + 1) / 2 = -(((m : ℝ) + 1) / 2) by
        push_cast; ring]
    simp only [downPoly, eval_C]
    push_cast
    ring
  | succ n ih =>
    have hk : -((n : ℤ) + 1) + 1 < m := by omega
    have htu : ∀ τ : ℝ, 0 < τ → 0 < τ ^ 2 + ‖x‖ ^ 2 := fun τ hτ => by positivity
    have hB := hasDerivAt_chainKernelB hm hk ht j x
    have hE := ((hasDerivAt_eval_mul_rpow (downPoly m (‖x‖ ^ 2) (C (-1)) n)
      ((m : ℝ) + 2 * n + 1) (htu t ht)).const_mul (poissonConst m * x j)).ofReal_comp
    have heq : (fun s => chainKernelB (-((n : ℤ) + 1)) j (x, s)) =ᶠ[𝓝 t] fun s =>
        ((poissonConst m * x j * ((downPoly m (‖x‖ ^ 2) (C (-1)) n).eval s *
          (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2)) : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds ht] with s hs
      rw [ih hs, mul_assoc]
    have h := (hB.congr_of_eventuallyEq heq.symm).unique hE
    rw [show -(((n + 1 : ℕ) : ℤ) + 1) = -((n : ℤ) + 1) - 1 by push_cast; ring, h]
    simp only [downPoly]
    congr 1
    rw [show -((m : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) + 1) / 2 = -((m : ℝ) + 2 * n + 1) / 2 - 1 by
      push_cast; ring]
    ring

/-! ## Green's function and its conjugate -/

/-- `A_k → 0` as `x₀ → ∞`, `k + 1 < m`. -/
theorem tendsto_chainKernelA_atTop (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (x : 𝔼) :
    Tendsto (fun t => chainKernelA k (x, t)) atTop (𝓝 0) :=
  tendsto_halfSpaceExt_atTop hm (isPowerSymbol_chainSymbol hk).halfSpaceSymbol x

theorem tendsto_chainKernelB_atTop (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (j : Fin m) (x : 𝔼) :
    Tendsto (fun t => chainKernelB k j (x, t)) atTop (𝓝 0) :=
  tendsto_halfSpaceExt_atTop hm (isPowerSymbol_chainSymbol_riesz hk j).halfSpaceSymbol x

/-- `(t² + u)^{−s} → 0` as `t → ∞`, `s > 0`. -/
theorem tendsto_sq_add_rpow_neg {u s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ => (t ^ 2 + u) ^ (-s)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hs).comp
    (tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero))

/-- **Green's function**: `A₀ = −c_m/(m − 1) |x|^{1−m}`, `m ≥ 2`. -/
theorem chainKernelA_zero_eq (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    chainKernelA 0 (x, t) =
      ((-(poissonConst m / ((m : ℝ) - 1)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hk : (0 : ℤ) + 1 < m := by omega
  refine eq_of_hasDerivAt_of_tendsto (f' := fun s => chainKernelA (-1) (x, s))
    (g := fun s => ((-(poissonConst m / ((m : ℝ) - 1)) *
      (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ))
    (fun s hs => by simpa using hasDerivAt_chainKernelA hm0 hk hs x) (fun s hs => ?_)
    (tendsto_chainKernelA_atTop hm0 hk x) ?_ ht
  · have hsu : 0 < s ^ 2 + ‖x‖ ^ 2 := by positivity
    have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2 + ‖x‖ ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (‖x‖ ^ 2)
    convert ((h1.rpow_const (p := -((m : ℝ) - 1) / 2) (Or.inl hsu.ne')).const_mul
      (-(poissonConst m / ((m : ℝ) - 1)))).ofReal_comp using 1
    rw [chainKernelA_neg_one hs, halfSpacePoisson_eq_rpow]
    congr 1
    rw [show -((m : ℝ) - 1) / 2 - 1 = -(((m : ℝ) + 1) / 2) by ring]
    field_simp
  · have h := ((tendsto_sq_add_rpow_neg (u := ‖x‖ ^ 2)
      (s := ((m : ℝ) - 1) / 2) (by linarith)).const_mul
        (-(poissonConst m / ((m : ℝ) - 1)))).ofReal
    simp only [mul_zero, Complex.ofReal_zero] at h
    exact h.congr fun t => by rw [neg_div]

/-! ## The functions `F_n` -/

/-- **`F_n(v) = ∫₀^v η^{n−1}(1 + η²)^{−(n+1)/2} dη`** [BDeBDeS14, (3.4)]. -/
def upPotF (n : ℕ) (v : ℝ) : ℝ :=
  ∫ η in (0 : ℝ)..v, η ^ (n - 1) * (1 + η ^ 2) ^ (-((n : ℝ) + 1) / 2)

theorem continuous_upPotF_integrand (n : ℕ) :
    Continuous fun η : ℝ => η ^ (n - 1) * (1 + η ^ 2) ^ (-((n : ℝ) + 1) / 2) :=
  (continuous_pow _).mul ((continuous_const.add (continuous_pow 2)).rpow_const fun η =>
    Or.inl (by positivity : (0 : ℝ) < 1 + η ^ 2).ne')

theorem hasDerivAt_upPotF (n : ℕ) (v : ℝ) :
    HasDerivAt (upPotF n) (v ^ (n - 1) * (1 + v ^ 2) ^ (-((n : ℝ) + 1) / 2)) v :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_upPotF_integrand n).intervalIntegrable _ _)
    ((continuous_upPotF_integrand n).stronglyMeasurableAtFilter _ _)
    (continuous_upPotF_integrand n).continuousAt

theorem upPotF_zero (n : ℕ) : upPotF n 0 = 0 := by simp [upPotF]

theorem continuous_upPotF (n : ℕ) : Continuous (upPotF n) :=
  continuous_iff_continuousAt.2 fun v => (hasDerivAt_upPotF n v).continuousAt

/-- `(1 + (a/s)²)^p = (s² + a²)^p / (s²)^p`. -/
theorem one_add_div_sq_rpow {a s : ℝ} (hs : 0 < s) (p : ℝ) :
    (1 + (a / s) ^ 2) ^ p = (s ^ 2 + a ^ 2) ^ p / (s ^ 2) ^ p := by
  have h2 : (0 : ℝ) < s ^ 2 := by positivity
  rw [show 1 + (a / s) ^ 2 = (s ^ 2 + a ^ 2) / s ^ 2 by field_simp,
    Real.div_rpow (by positivity) h2.le]

/-- `(s²)^{(n+1)/2} = s^{n+1}` for `s > 0`. -/
theorem sq_rpow_half {s : ℝ} (hs : 0 < s) (n : ℕ) : (s ^ 2) ^ (((n : ℝ) + 1) / 2) = s ^ (n + 1) := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- **`d/ds F_n(a/s) = −aⁿ (s² + a²)^{−(n+1)/2}`** for `a, s > 0`, `n ≥ 1`. -/
theorem hasDerivAt_upPotF_div {n : ℕ} (hn : 1 ≤ n) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (fun s => upPotF n (a / s))
      (-(a ^ n * (s ^ 2 + a ^ 2) ^ (-((n : ℝ) + 1) / 2))) s := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : HasDerivAt (fun s : ℝ => a / s) (-(a / s ^ 2)) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hs.ne').const_mul a
  refine ((hasDerivAt_upPotF (n + 1) (a / s)).comp s h1).congr_deriv ?_
  rw [one_add_div_sq_rpow hs, neg_div, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), sq_rpow_half hs]
  simp only [add_tsub_cancel_right, div_pow]
  field_simp
  ring

/-- `F_n(a/s) → 0` as `s → ∞`. -/
theorem tendsto_upPotF_div_atTop (n : ℕ) (a : ℝ) :
    Tendsto (fun s : ℝ => upPotF n (a / s)) atTop (𝓝 0) := by
  have h := ((continuous_upPotF n).tendsto 0).comp
    ((tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ)))
  rw [upPotF_zero] at h
  exact h

/-- **The conjugate of Green's function**: `B₀⁽ʲ⁾ = c_m (xⱼ/|x̲|^m) F_m(|x̲|/x₀)`, `m ≥ 2`,
`x̲ ≠ 0`. -/
theorem chainKernelB_zero_eq (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m) {x : 𝔼}
    (hx : x ≠ 0) :
    chainKernelB 0 j (x, t) =
      ((poissonConst m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hk : (0 : ℤ) + 1 < m := by omega
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine eq_of_hasDerivAt_of_tendsto (f' := fun s => chainKernelB (-1) j (x, s))
    (g := fun s => ((poissonConst m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / s) : ℝ) : ℂ))
    (fun s hs => by simpa using hasDerivAt_chainKernelB hm0 hk hs j x) (fun s hs => ?_)
    (tendsto_chainKernelB_atTop hm0 hk j x) ?_ ht
  · refine ((hasDerivAt_upPotF_div (by omega : 1 ≤ m) ha hs).const_mul
      (poissonConst m * (x j / ‖x‖ ^ m))).ofReal_comp.congr_deriv ?_
    rw [chainKernelB_neg_one hs, halfSpaceConjPoisson_eq_rpow, neg_div]
    have hp : (‖x‖ : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 ha.ne')
    push_cast
    field_simp
  · have h := ((tendsto_upPotF_div_atTop m ‖x‖).const_mul (poissonConst m * (x j / ‖x‖ ^ m))).ofReal
    simpa using h

/-- `0 ≤ F_n(v) ≤ vⁿ/n` for `v ≥ 0`, `n ≥ 1`. -/
theorem upPotF_le {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ upPotF n v ∧ upPotF n v ≤ v ^ n / n := by
  have hle : ∀ η ∈ Icc (0 : ℝ) v, η ^ (n - 1) * (1 + η ^ 2) ^ (-((n : ℝ) + 1) / 2) ≤
      η ^ (n - 1) := fun η hη => by
    refine mul_le_of_le_one_right (pow_nonneg hη.1 _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg η]) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith))
  have h0 : ∀ η ∈ Icc (0 : ℝ) v, 0 ≤ η ^ (n - 1) * (1 + η ^ 2) ^ (-((n : ℝ) + 1) / 2) :=
    fun η hη => mul_nonneg (pow_nonneg hη.1 _) (by positivity)
  refine ⟨intervalIntegral.integral_nonneg hv h0, ?_⟩
  calc upPotF n v ≤ ∫ η in (0 : ℝ)..v, η ^ (n - 1) :=
        intervalIntegral.integral_mono_on hv ((continuous_upPotF_integrand n).intervalIntegrable _ _)
          ((continuous_pow _).intervalIntegrable _ _) hle
    _ = v ^ n / n := by
        rw [integral_pow, show n - 1 + 1 = n by omega]
        have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
          rw [Nat.cast_sub hn]; push_cast; ring
        rw [this]
        simp [zero_pow (by omega : n ≠ 0)]

/-- `s^p F_n(a/s) → 0` as `s → ∞`, for `p < n`, `n ≥ 1`, `a ≥ 0`. -/
theorem tendsto_pow_mul_upPotF_div_atTop {n p : ℕ} (hn : 1 ≤ n) (hp : p < n) {a : ℝ}
    (ha : 0 ≤ a) : Tendsto (fun s : ℝ => s ^ p * upPotF n (a / s)) atTop (𝓝 0) := by
  have hb : Tendsto (fun s : ℝ => a ^ n / n * (s ^ (n - p))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : n - p ≠ 0))).const_mul
      (a ^ n / n)
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact mul_nonneg (pow_nonneg hs.le _) (upPotF_le hn (div_nonneg ha hs.le)).1
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have h := (upPotF_le hn (div_nonneg ha hs.le)).2
    calc s ^ p * upPotF n (a / s) ≤ s ^ p * ((a / s) ^ n / n) := by gcongr
      _ = a ^ n / n * (s ^ (n - p))⁻¹ := by
        rw [div_pow]
        have hs' : s ^ n = s ^ p * s ^ (n - p) := by rw [← pow_add]; congr 1; omega
        rw [hs']
        field_simp

/-! ## The upstream potentials in closed form -/

/-- `d/ds (s² + a²)^{−p} = −2ps(s² + a²)^{−p−1}`. -/
theorem hasDerivAt_sq_add_rpow (a p : ℝ) {s : ℝ} (hs : 0 < s ^ 2 + a ^ 2) :
    HasDerivAt (fun s : ℝ => (s ^ 2 + a ^ 2) ^ (-p))
      (-(2 * p * s * (s ^ 2 + a ^ 2) ^ (-p - 1))) s := by
  have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2 + a ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (a ^ 2)
  convert h1.rpow_const (p := -p) (Or.inl hs.ne') using 1
  ring

/-- **`A₁ = c_m/(m − 1) |x̲|^{2−m} F_{m−2}(|x̲|/x₀)`**, `m ≥ 3`, `x̲ ≠ 0`. -/
theorem chainKernelA_one_eq (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) {x : 𝔼} (hx : x ≠ 0) :
    chainKernelA 1 (x, t) = ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) *
      upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hk : (1 : ℤ) + 1 < m := by omega
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine eq_of_hasDerivAt_of_tendsto (f' := fun s => chainKernelA 0 (x, s))
    (g := fun s => ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) *
      upPotF (m - 2) (‖x‖ / s) : ℝ) : ℂ))
    (fun s hs => by simpa using hasDerivAt_chainKernelA hm0 hk hs x) (fun s hs => ?_)
    (tendsto_chainKernelA_atTop hm0 hk x) ?_ ht
  · refine ((hasDerivAt_upPotF_div (by omega : 1 ≤ m - 2) ha hs).const_mul
      (poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2))).ofReal_comp.congr_deriv ?_
    rw [chainKernelA_zero_eq (by omega) hs]
    have hp : ‖x‖ ^ (m - 2) ≠ 0 := pow_ne_zero _ ha.ne'
    have he : -(((m - 2 : ℕ) : ℝ) + 1) / 2 = -((m : ℝ) - 1) / 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [he]
    congr 1
    field_simp
  · have h := ((tendsto_upPotF_div_atTop (m - 2) ‖x‖).const_mul
      (poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2))).ofReal
    simpa using h

/-- **`A₁(x₀, 0) = c_m/((m − 1)(m − 2)) x₀^{2−m}`**, `m ≥ 3`. -/
theorem chainKernelA_one_zero (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    chainKernelA 1 ((0 : 𝔼), t) =
      ((poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (t ^ (m - 2))⁻¹ : ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hk : (1 : ℤ) + 1 < m := by omega
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine eq_of_hasDerivAt_of_tendsto (f' := fun s => chainKernelA 0 ((0 : 𝔼), s))
    (g := fun s => ((poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (s ^ (m - 2))⁻¹ : ℝ) : ℂ))
    (fun s hs => by simpa using hasDerivAt_chainKernelA hm0 hk hs 0) (fun s hs => ?_)
    (tendsto_chainKernelA_atTop hm0 hk 0) ?_ ht
  · have hd := ((hasDerivAt_pow (m - 2) s).inv (pow_ne_zero _ hs.ne')).const_mul
      (poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 2)))
    refine hd.ofReal_comp.congr_deriv ?_
    rw [chainKernelA_zero_eq (by omega) hs, norm_zero]
    have hs2 : (s ^ 2 + 0 ^ 2) ^ (-((m : ℝ) - 1) / 2) = (s ^ (m - 1))⁻¹ := by
      rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le,
        show ((2 : ℕ) : ℝ) * (-((m : ℝ) - 1) / 2) = -(((m - 1 : ℕ) : ℝ)) by
          rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_neg hs.le, Real.rpow_natCast]
    rw [hs2, hm2]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp only [show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 1 - 1 = n by omega]
    have hn1 : ((n + 3 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
    have hn2 : ((n + 3 : ℕ) : ℝ) - 2 ≠ 0 := by push_cast; linarith
    have hs0 : s ≠ 0 := hs.ne'
    congr 1
    field_simp
    ring
  · have h := ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : m - 2 ≠ 0))).const_mul
      (poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 2)))).ofReal
    simpa using h

/-- **`B₁⁽ʲ⁾ = c_m x₀ (xⱼ/|x̲|^m) F_m(|x̲|/x₀) − c_m/(m − 1) xⱼ/|x|^{m−1}`**, `m ≥ 3`, `x̲ ≠ 0`. -/
theorem chainKernelB_one_eq (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m) {x : 𝔼}
    (hx : x ≠ 0) :
    chainKernelB 1 j (x, t) = ((poissonConst m * t * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) -
      poissonConst m / ((m : ℝ) - 1) * x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hk : (1 : ℤ) + 1 < m := by omega
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  refine eq_of_hasDerivAt_of_tendsto (f' := fun s => chainKernelB 0 j (x, s))
    (g := fun s => ((poissonConst m * s * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / s) -
      poissonConst m / ((m : ℝ) - 1) * x j * (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ))
    (fun s hs => by simpa using hasDerivAt_chainKernelB hm0 hk hs j x) (fun s hs => ?_)
    (tendsto_chainKernelB_atTop hm0 hk j x) ?_ ht
  · have hsu : 0 < s ^ 2 + ‖x‖ ^ 2 := by positivity
    have hd := (((hasDerivAt_id s).const_mul (poissonConst m)).mul_const (x j / ‖x‖ ^ m)).mul
      (hasDerivAt_upPotF_div (by omega : 1 ≤ m) ha hs) |>.sub
        ((hasDerivAt_sq_add_rpow ‖x‖ (((m : ℝ) - 1) / 2) hsu).const_mul
          (poissonConst m / ((m : ℝ) - 1) * x j))
    refine (hd.ofReal_comp.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        simp only [Pi.sub_apply, Pi.mul_apply, id_eq, neg_div])
    rw [chainKernelB_zero_eq (by omega) hs j hx]
    have hp : ‖x‖ ^ m ≠ 0 := pow_ne_zero _ ha.ne'
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have he : -(((m : ℝ) - 1) / 2) - 1 = -((m : ℝ) + 1) / 2 := by ring
    rw [he]
    congr 1
    simp only [id]
    field_simp
    ring
  · have h1 := ((tendsto_pow_mul_upPotF_div_atTop (n := m) (p := 1) (by omega) (by omega)
      (norm_nonneg x)).const_mul (poissonConst m * (x j / ‖x‖ ^ m)))
    have h2 := (tendsto_sq_add_rpow_neg (u := ‖x‖ ^ 2) (s := ((m : ℝ) - 1) / 2)
      (by linarith)).const_mul (poissonConst m / ((m : ℝ) - 1) * x j)
    have h := (h1.sub h2).ofReal
    simp only [mul_zero, sub_zero, Complex.ofReal_zero, pow_one] at h
    refine h.congr fun s => ?_
    congr 1
    rw [neg_div]
    ring

/-- **`A₂ = c_m/(m − 1) x₀ |x̲|^{2−m} F_{m−2}(|x̲|/x₀) − c_m/((m − 1)(m − 3)) |x|^{3−m}`**,
`m ≥ 4`, `x̲ ≠ 0`. -/
theorem chainKernelA_two_eq (hm : 4 ≤ m) {t : ℝ} (ht : 0 < t) {x : 𝔼} (hx : x ≠ 0) :
    chainKernelA 2 (x, t) = ((poissonConst m / ((m : ℝ) - 1) * t / ‖x‖ ^ (m - 2) *
        upPotF (m - 2) (‖x‖ / t) -
      poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 3)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) :
        ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hk : (2 : ℤ) + 1 < m := by omega
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  refine eq_of_hasDerivAt_of_tendsto (f' := fun s => chainKernelA 1 (x, s))
    (g := fun s => ((poissonConst m / ((m : ℝ) - 1) * s / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / s) -
      poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 3)) * (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) :
        ℝ) : ℂ))
    (fun s hs => by simpa using hasDerivAt_chainKernelA hm0 hk hs x) (fun s hs => ?_)
    (tendsto_chainKernelA_atTop hm0 hk x) ?_ ht
  · have hsu : 0 < s ^ 2 + ‖x‖ ^ 2 := by positivity
    have hd := ((((hasDerivAt_id s).const_mul (poissonConst m / ((m : ℝ) - 1))).div_const
      (‖x‖ ^ (m - 2))).mul (hasDerivAt_upPotF_div (by omega : 1 ≤ m - 2) ha hs)).sub
        ((hasDerivAt_sq_add_rpow ‖x‖ (((m : ℝ) - 3) / 2) hsu).const_mul
          (poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 3))))
    refine (hd.ofReal_comp.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        simp only [Pi.sub_apply, Pi.mul_apply, id_eq, neg_div])
    rw [chainKernelA_one_eq (by omega) hs hx]
    have hp : ‖x‖ ^ (m - 2) ≠ 0 := pow_ne_zero _ ha.ne'
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm3 : (m : ℝ) - 3 ≠ 0 := by linarith
    have he : -(((m - 2 : ℕ) : ℝ) + 1) / 2 = -(((m : ℝ) - 3) / 2) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [he]
    congr 1
    simp only [id]
    field_simp
    ring
  · have h1 := ((tendsto_pow_mul_upPotF_div_atTop (n := m - 2) (p := 1) (by omega) (by omega)
      (norm_nonneg x)).const_mul (poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2)))
    have h2 := (tendsto_sq_add_rpow_neg (u := ‖x‖ ^ 2) (s := ((m : ℝ) - 3) / 2)
      (by linarith)).const_mul (poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 3)))
    have h := (h1.sub h2).ofReal
    simp only [mul_zero, sub_zero, Complex.ofReal_zero, pow_one] at h
    refine h.congr fun s => ?_
    congr 1
    rw [neg_div]
    ring

/-- **`B₂⁽ʲ⁾ = ½c_m xⱼ |x|²/|x̲|^m F_m(|x̲|/x₀) − ½c_m (m − 3)/(m − 1) xⱼ/|x̲|^{m−2}
F_{m−2}(|x̲|/x₀)`**, `m ≥ 4`, `x̲ ≠ 0`. -/
theorem chainKernelB_two_eq (hm : 4 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m) {x : 𝔼}
    (hx : x ≠ 0) :
    chainKernelB 2 j (x, t) = ((poissonConst m / 2 * x j * (t ^ 2 + ‖x‖ ^ 2) / ‖x‖ ^ m *
        upPotF m (‖x‖ / t) -
      ((m : ℝ) - 3) / ((m : ℝ) - 1) * (poissonConst m / 2) * x j / ‖x‖ ^ (m - 2) *
        upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) := by
  have hm0 : 0 < m := by omega
  have hk : (2 : ℤ) + 1 < m := by omega
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  refine eq_of_hasDerivAt_of_tendsto (f' := fun s => chainKernelB 1 j (x, s))
    (g := fun s => ((poissonConst m / 2 * x j * (s ^ 2 + ‖x‖ ^ 2) / ‖x‖ ^ m * upPotF m (‖x‖ / s) -
      ((m : ℝ) - 3) / ((m : ℝ) - 1) * (poissonConst m / 2) * x j / ‖x‖ ^ (m - 2) *
        upPotF (m - 2) (‖x‖ / s) : ℝ) : ℂ))
    (fun s hs => by simpa using hasDerivAt_chainKernelB hm0 hk hs j x) (fun s hs => ?_)
    (tendsto_chainKernelB_atTop hm0 hk j x) ?_ ht
  · have h1 : HasDerivAt (fun τ : ℝ => τ ^ 2 + ‖x‖ ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).add_const (‖x‖ ^ 2)
    have hd := ((((h1.const_mul (poissonConst m / 2 * x j)).div_const (‖x‖ ^ m)).mul
      (hasDerivAt_upPotF_div (by omega : 1 ≤ m) ha hs)).sub
        ((hasDerivAt_upPotF_div (by omega : 1 ≤ m - 2) ha hs).const_mul
          (((m : ℝ) - 3) / ((m : ℝ) - 1) * (poissonConst m / 2) * x j / ‖x‖ ^ (m - 2))))
    refine (hd.ofReal_comp.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        simp only [Pi.sub_apply, Pi.mul_apply])
    rw [chainKernelB_one_eq (by omega) hs j hx]
    have hp : ‖x‖ ^ (m - 2) ≠ 0 := pow_ne_zero _ ha.ne'
    have hp' : ‖x‖ ^ m ≠ 0 := pow_ne_zero _ ha.ne'
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hsu : 0 < s ^ 2 + ‖x‖ ^ 2 := by positivity
    have he : -(((m - 2 : ℕ) : ℝ) + 1) / 2 = -((m : ℝ) - 1) / 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have he' : (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) * (s ^ 2 + ‖x‖ ^ 2) =
        (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add_one hsu.ne']
      congr 1; ring
    rw [he]
    have e1 : poissonConst m / 2 * x j * (s ^ 2 + ‖x‖ ^ 2) / ‖x‖ ^ m *
        -(‖x‖ ^ m * (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 1) / 2)) =
        -(poissonConst m / 2 * x j) * (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) := by
      rw [← he']; field_simp
    have e2 : ((m : ℝ) - 3) / ((m : ℝ) - 1) * (poissonConst m / 2) * x j / ‖x‖ ^ (m - 2) *
        -(‖x‖ ^ (m - 2) * (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2)) =
        -(((m : ℝ) - 3) / ((m : ℝ) - 1) * (poissonConst m / 2) * x j) *
          (s ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) := by
      field_simp
    rw [e1, e2]
    congr 1
    field_simp
    ring
  · have h1 := ((tendsto_pow_mul_upPotF_div_atTop (n := m) (p := 2) (by omega) (by omega)
      (norm_nonneg x)).const_mul (poissonConst m / 2 * x j / ‖x‖ ^ m))
    have h1' := ((tendsto_upPotF_div_atTop m ‖x‖).const_mul
      (poissonConst m / 2 * x j * ‖x‖ ^ 2 / ‖x‖ ^ m))
    have h2 := ((tendsto_upPotF_div_atTop (m - 2) ‖x‖).const_mul
      (((m : ℝ) - 3) / ((m : ℝ) - 1) * (poissonConst m / 2) * x j / ‖x‖ ^ (m - 2)))
    have h := ((h1.add h1').sub h2).ofReal
    simp only [mul_zero, add_zero, sub_zero, Complex.ofReal_zero] at h
    refine h.congr fun s => ?_
    congr 1
    have hp' : ‖x‖ ^ m ≠ 0 := pow_ne_zero _ ha.ne'
    field_simp

/-! ## `F_n(+∞)`, the recurrence and `F̃` -/

/-- `F_n(+∞) = √π Γ(n/2)/(2Γ((n + 1)/2))`. -/
abbrev upPotFInf (n : ℕ) : ℝ :=
  Real.sqrt π * Real.Gamma ((n : ℝ) / 2) / (2 * Real.Gamma (((n : ℝ) + 1) / 2))

/-- **`∫₀^∞ η^{n−1}(1 + η²)^{−(n+1)/2} dη = √π Γ(n/2)/(2Γ((n + 1)/2))`**, in polar coordinates
from `∫_{ℝⁿ} P₁ = 1`. -/
theorem integral_Ioi_upPotF_integrand {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun y : ℝ => y ^ (n - 1) * (1 + y ^ 2) ^ (-((n : ℝ) + 1) / 2)) (Ioi 0) ∧
      ∫ y in Ioi (0 : ℝ), y ^ (n - 1) * (1 + y ^ 2) ^ (-((n : ℝ) + 1) / 2) = upPotFInf n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set f : ℝ → ℝ := fun r => (1 + r ^ 2) ^ (-((n : ℝ) + 1) / 2)
  have hP : ∀ x : EuclideanSpace ℝ (Fin n), halfSpacePoisson n 1 x = poissonConst n * f ‖x‖ := by
    intro x
    rw [halfSpacePoisson_eq_rpow]
    simp only [f, one_pow, mul_one, neg_div]
  have hc : 0 < poissonConst n := by
    unfold poissonConst
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
    positivity
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hfi : Integrable fun x : EuclideanSpace ℝ (Fin n) => f ‖x‖ := by
    have h := (integrable_halfSpacePoisson (n := n) one_pos).const_mul (poissonConst n)⁻¹
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [hP, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hint := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))).1 hfi
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hint
  refine ⟨hint, ?_⟩
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) f
  have h2 : ∫ x : EuclideanSpace ℝ (Fin n), f ‖x‖ = (poissonConst n)⁻¹ := by
    have := integral_halfSpacePoisson (n := n) one_pos
    simp only [hP, integral_const_mul] at this
    exact eq_inv_of_mul_eq_one_right this
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul] at h1
  rw [h2, Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin] at h1
  simp only [ENNReal.ofReal_one, one_pow, one_mul] at h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h1
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) = (n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hπ : Real.pi ^ (((n : ℝ) + 1) / 2) = Real.sqrt π ^ n * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have hGp := Real.Gamma_pos_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by positivity)
  have hGp' := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity)
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold poissonConst at h1
  rw [hG, hπ] at h1
  unfold upPotFInf
  simp only [f] at h1
  field_simp at h1 ⊢
  linarith

/-- **`F_n(v) → √π Γ(n/2)/(2Γ((n + 1)/2))`** as `v → ∞`. -/
theorem tendsto_upPotF_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (upPotF n) atTop (𝓝 (upPotFInf n)) := by
  obtain ⟨hi, hv⟩ := integral_Ioi_upPotF_integrand hn
  rw [← hv]
  exact intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id

/-- **The recurrence of `F_n`**: `F_n(v) = (n − 2)/(n − 1) F_{n−2}(v) −
1/(n − 1) v^{n−2}(1 + v²)^{−(n−1)/2}`, `n ≥ 3`. -/
theorem upPotF_recurrence {n : ℕ} (hn : 3 ≤ n) (v : ℝ) :
    upPotF n v = ((n : ℝ) - 2) / ((n : ℝ) - 1) * upPotF (n - 2) v -
      1 / ((n : ℝ) - 1) * (v ^ (n - 2) * (1 + v ^ 2) ^ (-((n : ℝ) - 1) / 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simp only [show k + 3 - 2 = k + 1 by omega]
  set D : ℝ → ℝ := fun v => upPotF (k + 3) v - (((k + 3 : ℕ) : ℝ) - 2) / (((k + 3 : ℕ) : ℝ) - 1) *
    upPotF (k + 1) v + 1 / (((k + 3 : ℕ) : ℝ) - 1) *
      (v ^ (k + 1) * (1 + v ^ 2) ^ (-(((k + 3 : ℕ) : ℝ) - 1) / 2))
  have hD : ∀ w, HasDerivAt D 0 w := fun w => by
    have hX : 0 < 1 + w ^ 2 := by positivity
    have h1 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * w) w := by
      simpa using (hasDerivAt_pow 2 w).const_add 1
    have h := ((hasDerivAt_upPotF (k + 3) w).sub ((hasDerivAt_upPotF (k + 1) w).const_mul
      ((((k + 3 : ℕ) : ℝ) - 2) / (((k + 3 : ℕ) : ℝ) - 1)))).add
      (((hasDerivAt_pow (k + 1) w).mul (h1.rpow_const (p := -(((k + 3 : ℕ) : ℝ) - 1) / 2)
        (Or.inl hX.ne'))).const_mul (1 / (((k + 3 : ℕ) : ℝ) - 1)))
    convert h using 1
    have hk1 : ((k + 3 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
    have hX1 : (1 + w ^ 2) ^ (-(((k + 3 : ℕ) : ℝ) - 1) / 2) =
        (1 + w ^ 2) * (1 + w ^ 2) ^ (-(((k + 3 : ℕ) : ℝ) - 1) / 2 - 1) := by
      conv_lhs => rw [show -(((k + 3 : ℕ) : ℝ) - 1) / 2 =
        (-(((k + 3 : ℕ) : ℝ) - 1) / 2 - 1) + 1 by ring, Real.rpow_add_one hX.ne']
      ring
    have e1 : -(((k + 3 : ℕ) : ℝ) + 1) / 2 = -(((k + 3 : ℕ) : ℝ) - 1) / 2 - 1 := by ring
    have e2 : -(((k + 1 : ℕ) : ℝ) + 1) / 2 = -(((k + 3 : ℕ) : ℝ) - 1) / 2 := by push_cast; ring
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 1 - 1 = k by omega, e1, e2]
    rw [hX1]
    field_simp
    push_cast
    ring
  have hc := is_const_of_deriv_eq_zero (fun w => (hD w).differentiableAt)
    (fun w => (hD w).deriv) v 0
  simp only [D, upPotF_zero, mul_zero, sub_zero, zero_pow (by omega : k + 1 ≠ 0), zero_mul,
    add_zero] at hc
  linarith

/-- `F̃_n(u) = ∫₀^u (1 + ζ²)^{−(n+1)/2} dζ`. -/
def upPotFt (n : ℕ) (u : ℝ) : ℝ := ∫ ζ in (0 : ℝ)..u, (1 + ζ ^ 2) ^ (-((n : ℝ) + 1) / 2)

/-- **`F̃_n(u) = F_n(+∞) − F_n(1/u)`** for `u > 0`, `n ≥ 1`. -/
theorem upPotFt_eq {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    upPotFt n u = upPotFInf n - upPotF n (1 / u) := by
  have hcont : Continuous fun ζ : ℝ => (1 + ζ ^ 2) ^ (-((n : ℝ) + 1) / 2) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun ζ =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ζ ^ 2).ne'
  have hFt : ∀ w, HasDerivAt (upPotFt n) ((1 + w ^ 2) ^ (-((n : ℝ) + 1) / 2)) w := fun w =>
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  set D : ℝ → ℝ := fun w => upPotFt n w + upPotF n (1 / w)
  have hD : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt D 0 w := fun w hw => by
    have h := (hFt w).add (hasDerivAt_upPotF_div hn one_pos hw)
    convert h using 1
    simp only [one_pow, one_mul, add_comm (w ^ 2) 1]
    ring
  have hc : ∀ w ∈ Ioi (0 : ℝ), D w = D u := fun w hw =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun w hw => (hD w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hD w hw).deriv) hw hu
  have hlim : Tendsto D (𝓝[>] 0) (𝓝 (upPotFInf n)) := by
    have h0 : Tendsto (upPotFt n) (𝓝[>] 0) (𝓝 0) := by
      have := ((hFt 0).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [upPotFt] using this
    have hinv : Tendsto (fun w : ℝ => 1 / w) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.congr fun w => (one_div w).symm
    have h1 : Tendsto (fun w : ℝ => upPotF n (1 / w)) (𝓝[>] 0) (𝓝 (upPotFInf n)) :=
      (tendsto_upPotF_atTop hn).comp hinv
    have h2 := h0.add h1
    rwa [zero_add] at h2
  have hD0 : Tendsto D (𝓝[>] 0) (𝓝 (D u)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun w hw => (hc w hw).symm)
  have := tendsto_nhds_unique hD0 hlim
  simp only [D] at this
  linarith

/-! ## The first downstream potentials -/

/-- **`A_{−2} = c_m(|x̲|² − m x₀²)/|x|^{m+3}`.** -/
theorem chainKernelA_neg_two_eq (hm : 0 < m) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    chainKernelA (-2) (x, t) = ((poissonConst m * (‖x‖ ^ 2 - m * t ^ 2) *
      (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 3) / 2) : ℝ) : ℂ) := by
  have h := chainKernelA_neg_eq hm 1 ht x
  rw [show (-2 : ℤ) = -(((1 : ℕ) : ℤ) + 1) by norm_num, h]
  congr 1
  simp [downPoly]
  ring_nf

/-- **`B_{−2}⁽ʲ⁾ = c_m(m + 1)x₀xⱼ/|x|^{m+3}`.** -/
theorem chainKernelB_neg_two_eq (hm : 0 < m) {t : ℝ} (ht : 0 < t) (j : Fin m) (x : 𝔼) :
    chainKernelB (-2) j (x, t) = ((poissonConst m * ((m : ℝ) + 1) * t * x j *
      (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 3) / 2) : ℝ) : ℂ) := by
  have h := chainKernelB_neg_eq hm 1 ht j x
  rw [show (-2 : ℤ) = -(((1 : ℕ) : ℤ) + 1) by norm_num, h]
  congr 1
  simp [downPoly]
  ring_nf

/-- **`A_{−3} = c_m(m(m + 1)x₀³ − 3(m + 1)x₀|x̲|²)/|x|^{m+5}`.** -/
theorem chainKernelA_neg_three_eq (hm : 0 < m) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    chainKernelA (-3) (x, t) = ((poissonConst m * (m * (m + 1) * t ^ 3 -
      3 * (m + 1) * t * ‖x‖ ^ 2) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 5) / 2) : ℝ) : ℂ) := by
  have h := chainKernelA_neg_eq hm 2 ht x
  rw [show (-3 : ℤ) = -(((2 : ℕ) : ℤ) + 1) by norm_num, h]
  congr 1
  simp [downPoly, Polynomial.derivative_pow]
  ring_nf

/-- **`A_{−4} = c_m(−m(m + 1)(m + 2)x₀⁴ + 6(m + 1)(m + 2)x₀²|x̲|² − 3(m + 1)|x̲|⁴)/|x|^{m+7}`.** -/
theorem chainKernelA_neg_four_eq (hm : 0 < m) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    chainKernelA (-4) (x, t) = ((poissonConst m * (-(m * (m + 1) * (m + 2)) * t ^ 4 +
      6 * (m + 1) * (m + 2) * t ^ 2 * ‖x‖ ^ 2 - 3 * (m + 1) * ‖x‖ ^ 4) *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 7) / 2) : ℝ) : ℂ) := by
  have h := chainKernelA_neg_eq hm 3 ht x
  rw [show (-4 : ℤ) = -(((3 : ℕ) : ℤ) + 1) by norm_num, h]
  congr 1
  simp [downPoly, Polynomial.derivative_pow]
  ring_nf

/-- **`B_{−3}⁽ʲ⁾ = c_m xⱼ(m + 1)(−(m + 2)x₀² + |x̲|²)/|x|^{m+5}`.** -/
theorem chainKernelB_neg_three_eq (hm : 0 < m) {t : ℝ} (ht : 0 < t) (j : Fin m) (x : 𝔼) :
    chainKernelB (-3) j (x, t) = ((poissonConst m * x j * ((m + 1) * (-((m + 2) * t ^ 2) +
      ‖x‖ ^ 2)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 5) / 2) : ℝ) : ℂ) := by
  have h := chainKernelB_neg_eq hm 2 ht j x
  rw [show (-3 : ℤ) = -(((2 : ℕ) : ℤ) + 1) by norm_num, h]
  congr 1
  simp [downPoly]
  ring_nf

/-- **`B_{−4}⁽ʲ⁾ = c_m xⱼ(m + 1)(m + 3)((m + 2)x₀³ − 3x₀|x̲|²)/|x|^{m+7}`.** -/
theorem chainKernelB_neg_four_eq (hm : 0 < m) {t : ℝ} (ht : 0 < t) (j : Fin m) (x : 𝔼) :
    chainKernelB (-4) j (x, t) = ((poissonConst m * x j * ((m + 1) * (m + 3) * ((m + 2) * t ^ 3 -
      3 * t * ‖x‖ ^ 2)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 7) / 2) : ℝ) : ℂ) := by
  have h := chainKernelB_neg_eq hm 3 ht j x
  rw [show (-4 : ℤ) = -(((3 : ℕ) : ℤ) + 1) by norm_num, h]
  congr 1
  simp [downPoly, Polynomial.derivative_pow]
  ring_nf

/-- `c_m/(m − 1) F_{m−2}(+∞) = (1/σ_m)(1/(m − 2))`, `σ_m = 2π^{m/2}/Γ(m/2)`, `m ≥ 3`. -/
theorem poissonConst_div_mul_upPotFInf (hm : 3 ≤ m) :
    poissonConst m / ((m : ℝ) - 1) * upPotFInf (m - 2) =
      1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (1 / ((m : ℝ) - 2)) := by
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have hc : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hx : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by linarith
  have hy : (0 : ℝ) < ((m : ℝ) - 1) / 2 := by linarith
  have hG1 : Real.Gamma (((m : ℝ) + 1) / 2) = ((m : ℝ) - 1) / 2 * Real.Gamma (((m : ℝ) - 1) / 2) := by
    rw [← Real.Gamma_add_one hy.ne']; ring_nf
  have hG2 : Real.Gamma ((m : ℝ) / 2) = ((m : ℝ) - 2) / 2 * Real.Gamma (((m : ℝ) - 2) / 2) := by
    rw [← Real.Gamma_add_one hx.ne']; ring_nf
  have hp : π ^ (((m : ℝ) + 1) / 2) = π ^ ((m : ℝ) / 2) * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; ring_nf
  have := Real.Gamma_pos_of_pos hx
  have := Real.Gamma_pos_of_pos hy
  have := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  have := Real.sqrt_pos.2 Real.pi_pos
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
  rw [upPotFInf, hc, poissonConst, hG1, hG2, hp, show ((m : ℝ) - 2 + 1) / 2 = ((m : ℝ) - 1) / 2 by
    ring]
  field_simp

/-- **[(5.10)] `A₁ = (1/σ_m)(1/(m − 2))|x̲|^{2−m} − c_m/(m − 1) |x̲|^{2−m} F̃_{m−2}(x₀/|x̲|)`**,
`m ≥ 3`, `x̲ ≠ 0`. -/
theorem chainKernelA_one_eq_upPotFt (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) {x : 𝔼} (hx : x ≠ 0) :
    chainKernelA 1 (x, t) =
      ((1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (1 / ((m : ℝ) - 2)) /
          ‖x‖ ^ (m - 2) -
        poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) * upPotFt (m - 2) (t / ‖x‖) : ℝ) : ℂ) := by
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [chainKernelA_one_eq hm ht hx, upPotFt_eq (by omega) (div_pos ht ha),
    ← poissonConst_div_mul_upPotFInf hm, one_div_div t]
  congr 1
  ring

/-- **The printed `A₁(x₀, 0) = 2/((m − 1)(m − 2)) x₀^{2−m}` fails**, already for `m = 3`, `x₀ = 1`:
the constant is `c_m = 2/σ_{m+1}`, not `2`. -/
theorem not_chainKernelA_one_zero_printed : ¬ ∀ m : ℕ, 3 ≤ m → ∀ t : ℝ, 0 < t →
    chainKernelA (m := m) 1 ((0 : EuclideanSpace ℝ (Fin m)), t) =
      ((2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (t ^ (m - 2))⁻¹ : ℝ) : ℂ) := by
  intro H
  have h := H 3 le_rfl 1 one_pos
  rw [chainKernelA_one_zero le_rfl one_pos] at h
  have h' := Complex.ofReal_injective h
  rw [poissonConst, show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((3 : ℝ) + 1) / 2 = 2 by norm_num,
    Real.Gamma_two, Real.rpow_two] at h'
  have := Real.two_le_pi
  have hπ : (0 : ℝ) < π ^ 2 := by positivity
  norm_num at h'
  field_simp at h'
  nlinarith

/-! ## The hypergeometric forms of `F_m` and `B₀` -/

/-- **[(3.4)] `F_m(v) = (v^m/m) ₂F₁((m + 1)/2, m/2; m/2 + 1; −v²)`** for `0 ≤ v < 1`, `m ≥ 1`:
the binomial series of `(1 + η²)^{−(m+1)/2}` integrated term by term. -/
theorem upPotF_eq_hypergeometric {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    upPotF n v = v ^ n / n *
      ordinaryHypergeometric (((n : ℝ) + 1) / 2) ((n : ℝ) / 2) ((n : ℝ) / 2 + 1) (-v ^ 2) := by
  have h := integral_pow_mul_one_add_mul_sq_rpow hn (((n : ℝ) + 1) / 2) 1 hv
    (by rw [abs_one, one_mul]; nlinarith)
  simp only [one_mul] at h
  rw [upPotF, ← h]
  congr 1; funext η; rw [neg_div]

/-- `η ↦ η/√(1 + η²)` has the derivative `(1 + η²)^{−3/2}`. -/
theorem hasDerivAt_div_sqrt_one_add_sq (η : ℝ) :
    HasDerivAt (fun η : ℝ => η / √(1 + η ^ 2)) ((1 + η ^ 2) ^ (-(3 / 2 : ℝ))) η := by
  have hu : 0 < 1 + η ^ 2 := by positivity
  have hs : HasDerivAt (fun η : ℝ => √(1 + η ^ 2)) (η / √(1 + η ^ 2)) η := by
    have := ((hasDerivAt_pow 2 η).const_add 1).sqrt hu.ne'
    convert this using 1
    field_simp
    ring
  convert (hasDerivAt_id' η).div hs (Real.sqrt_pos.2 hu).ne' using 1
  have hsq := Real.sq_sqrt hu.le
  have hr : (1 + η ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / (√(1 + η ^ 2) * (1 + η ^ 2)) := by
    rw [Real.rpow_neg hu.le, Real.sqrt_eq_rpow, ← Real.rpow_add_one hu.ne', one_div]
    norm_num
  rw [hr]
  have : 0 < √(1 + η ^ 2) := Real.sqrt_pos.2 hu
  field_simp
  rw [hsq]
  simp

/-- **The substitution `t = η/√(1 + η²)`**: `F_m(v) = ∫₀^{v/√(1+v²)} t^{m−1}(1 − t²)^{−1/2} dt`. -/
theorem upPotF_eq_integral_div_sqrt {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    upPotF n v = ∫ t in (0 : ℝ)..v / √(1 + v ^ 2),
      t ^ (n - 1) * (1 + (-1) * t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hf : ∀ η : ℝ, η / √(1 + η ^ 2) ∈ Ioo (-1 : ℝ) 1 := fun η => by
    have hu : 0 < 1 + η ^ 2 := by positivity
    have hs := Real.sqrt_pos.2 hu
    have hsq := Real.sq_sqrt hu.le
    have h1 : |η| < √(1 + η ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    constructor
    · rw [lt_div_iff₀ hs]; linarith [neg_abs_le η]
    · rw [div_lt_iff₀ hs]; linarith [le_abs_self η]
  have hg : ContinuousOn (fun t : ℝ => t ^ (n - 1) * (1 + (-1) * t ^ 2) ^ (-(1 / 2 : ℝ)))
      (Ioo (-1) 1) := fun t ht => by
    have : 0 < 1 + (-1) * t ^ 2 := by nlinarith [ht.1, ht.2]
    exact ((continuous_pow _).continuousAt.mul
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousAt.rpow_const
        (Or.inl this.ne'))).continuousWithinAt
  have key := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := v)
    (f := fun η : ℝ => η / √(1 + η ^ 2)) (f' := fun η => (1 + η ^ 2) ^ (-(3 / 2 : ℝ)))
    (g := fun t : ℝ => t ^ (n - 1) * (1 + (-1) * t ^ 2) ^ (-(1 / 2 : ℝ)))
    (fun η _ => hasDerivAt_div_sqrt_one_add_sq η)
    (fun η _ => ((continuous_const.add (continuous_pow 2)).continuousAt.rpow_const
      (Or.inl (show (1 : ℝ) + η ^ 2 ≠ 0 by positivity))).continuousWithinAt)
    (hg.mono (by rintro _ ⟨η, -, rfl⟩; exact hf η))
  simp only [zero_div, Function.comp_def] at key
  rw [← key, upPotF]
  refine intervalIntegral.integral_congr fun η _ => ?_
  have hu : 0 < 1 + η ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hu
  have hsq := Real.sq_sqrt hu.le
  have h1 : 1 + (-1) * (η / √(1 + η ^ 2)) ^ 2 = (1 + η ^ 2)⁻¹ := by
    rw [div_pow, hsq]; field_simp; ring
  rw [h1, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, div_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((1 + η ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hu.le]
  rw [div_eq_mul_inv (η ^ (n - 1)), ← Real.rpow_neg hu.le, neg_neg, mul_assoc, mul_assoc,
    ← Real.rpow_add hu,
    ← Real.rpow_add hu]
  congr 2
  push_cast [Nat.cast_sub hn]
  ring

/-- **[(3.4)] for every `v ≥ 0`, in Pfaff's form**: `F_m(v) = (v^m/(m(1 + v²)^{m/2}))
₂F₁(1/2, m/2; m/2 + 1; v²/(1 + v²))`, the argument in `[0, 1)`; on `[0, 1)` it is the printed
`(v^m/m) ₂F₁((m + 1)/2, m/2; m/2 + 1; −v²)` by Pfaff's transformation. -/
theorem upPotF_eq_hypergeometric_pfaff {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v) :
    upPotF n v = v ^ n / (n * √(1 + v ^ 2) ^ n) *
      ordinaryHypergeometric (1 / 2 : ℝ) ((n : ℝ) / 2) ((n : ℝ) / 2 + 1) (v ^ 2 / (1 + v ^ 2)) := by
  have hu : 0 < 1 + v ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 hu
  have hsq := Real.sq_sqrt hu.le
  have hw : (v / √(1 + v ^ 2)) ^ 2 = v ^ 2 / (1 + v ^ 2) := by rw [div_pow, hsq]
  have h := integral_pow_mul_one_add_mul_sq_rpow hn (1 / 2) (-1) (x := v / √(1 + v ^ 2))
    (by positivity) (by rw [abs_neg, abs_one, one_mul, hw, div_lt_one hu]; linarith)
  rw [upPotF_eq_integral_div_sqrt hn v, h, neg_mul, one_mul, neg_neg, hw, div_pow]
  ring

/-- `F_m(0) = 0` is the value of the odd coordinate: **`B₀(x₀, 0) = 0`**, as every `B_k`'s, the
symbol being odd. -/
theorem chainKernelB_zero_point (k : ℤ) (j : Fin m) (t : ℝ) :
    chainKernelB k j ((0 : 𝔼), t) = 0 := by
  rw [chainKernelB, halfSpaceExt, Real.fourierInv_eq]
  simp only [inner_zero_right, Circle.smul_def, smul_eq_mul]
  set f : 𝔼 → ℂ := fun ξ => (Real.fourierChar (0 : ℝ) : ℂ) * ((Real.exp (-(2 * π * ‖ξ‖ * t)) : ℂ) *
    (chainSymbol k ξ * -rieszCoordSymbol j ξ))
  have hodd : ∀ ξ, f (-ξ) = -f ξ := fun ξ => by
    simp only [f, norm_neg, rieszCoordSymbol_apply, PiLp.neg_apply, neg_div, chainSymbol]
    push_cast; ring
  have h := integral_neg_eq_self f volume
  simp only [hodd, integral_neg] at h
  change ∫ ξ, f ξ = 0
  linear_combination -h / 2

/-- **[(3.6)] `B₀ = (c_m/m)(x̲/x₀^m) ₂F₁(m/2, (m + 1)/2; m/2 + 1; −|x̲|²/x₀²)`**, in each
coordinate, for `|x̲| < x₀`, `m ≥ 2`. -/
theorem chainKernelB_zero_eq_hypergeometric (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m) {x : 𝔼}
    (hx : ‖x‖ < t) :
    chainKernelB 0 j (x, t) = ((poissonConst m / m * (x j / t ^ m) *
      ordinaryHypergeometric ((m : ℝ) / 2) (((m : ℝ) + 1) / 2) ((m : ℝ) / 2 + 1)
        (-(‖x‖ ^ 2 / t ^ 2)) : ℝ) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [chainKernelB_zero_point]
  have ha := norm_pos_iff.2 hx0
  rw [chainKernelB_zero_eq hm ht j hx0, upPotF_eq_hypergeometric (by omega) (by positivity)
    ((div_lt_one ht).2 hx), ordinaryHypergeometric, ordinaryHypergeometricSeries_symm,
    ← ordinaryHypergeometric, div_pow]
  congr 1
  field_simp

/-- **[(3.6)] for every `x̲`, in Pfaff's form**: `B₀ = (c_m/m)(x̲/|x|^m)
₂F₁(1/2, m/2; m/2 + 1; |x̲|²/|x|²)`, `|x|² = x₀² + |x̲|²`, in each coordinate, `m ≥ 2`. -/
theorem chainKernelB_zero_eq_hypergeometric_pfaff (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    (x : 𝔼) :
    chainKernelB 0 j (x, t) = ((poissonConst m / m * (x j / √(t ^ 2 + ‖x‖ ^ 2) ^ m) *
      ordinaryHypergeometric (1 / 2 : ℝ) ((m : ℝ) / 2) ((m : ℝ) / 2 + 1)
        (‖x‖ ^ 2 / (t ^ 2 + ‖x‖ ^ 2)) : ℝ) : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [chainKernelB_zero_point]
  have ha := norm_pos_iff.2 hx0
  have hu : 0 < t ^ 2 + ‖x‖ ^ 2 := by positivity
  have hq : 1 + (‖x‖ / t) ^ 2 = (t ^ 2 + ‖x‖ ^ 2) / t ^ 2 := by field_simp
  have hsq : √((t ^ 2 + ‖x‖ ^ 2) / t ^ 2) = √(t ^ 2 + ‖x‖ ^ 2) / t := by
    rw [Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht.le]
  rw [chainKernelB_zero_eq hm ht j hx0, upPotF_eq_hypergeometric_pfaff (by omega) (by positivity),
    hq, hsq, show (‖x‖ / t) ^ 2 / ((t ^ 2 + ‖x‖ ^ 2) / t ^ 2) = ‖x‖ ^ 2 / (t ^ 2 + ‖x‖ ^ 2) by
      field_simp]
  have := Real.sqrt_pos.2 hu
  congr 1
  field_simp
  rw [div_pow, div_pow]
  ring

end ClassicalAnalysis
