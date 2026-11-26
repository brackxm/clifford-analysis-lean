/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PotentialClosedForms
public import ClassicalAnalysis.HalfSpace.HarmonicRepresentation

/-!
# The potentials of the chain across the boundary `ℝᵐ`

[BDeBDeS15, §3]. The potentials `A_k`, `B_k⁽ʲ⁾` of [BDeBDeS14] live in `x₀ > 0`
(`ClassicalAnalysis/HalfSpace/PotentialClosedForms.lean`). In `x₀ < 0` the potentials of the chain,
decaying as `x₀ → −∞` and conjugate harmonic, are `A⁻_k(x̲, x₀) = (−1)ᵏA_k(x̲, −x₀)` and
`B⁻_k(x̲, x₀) = (−1)^{k+1}B_k(x̲, −x₀)` (`chainKernelALower`, `chainKernelBLower`). The printed closed
forms of [BDeBDeS15, §3], read with `F_n(v) = ∫₀^v η^{n−1}(1 + η²)^{−(n+1)/2} dη` at the negative
argument `|x̲|/x₀`, are reflections of the upper ones through `F_n(−v) = (−1)ⁿF_n(v)` (`upPotF_neg`).

* `upPotF_neg`, `tendsto_upPotF_atBot` — `F_n(−v) = (−1)ⁿF_n(v)`, `F_n(−∞) = (−1)ⁿF_n(+∞)`;
* `tendsto_chainKernelA_zero_boundary`, `tendsto_chainKernelA_one_boundary`,
  `tendsto_chainKernelB_zero_boundary`, `tendsto_chainKernelB_one_boundary` — the pointwise limits
  `x₀ → 0+` of `A₀`, `A₁`, `B₀`, `B₁` at `x̲ ≠ 0`;
* `formula_B_zero_neg`, `formula_A_one_neg`, … — the printed closed forms at
  `x₀ < 0` as reflections;
* `not_contDiffOn_of_tendsto_fderiv_ne` — a function whose `x₀`-derivative has distinct limits
  from above and below at a point of `ℝᵐ` is not `C¹` there; `not_contDiffOn_A_one_even`,
  `not_contDiffOn_A_two_odd`, `not_contDiffOn_B_one_odd`, `not_contDiffOn_B_two_even` — the
  printed potentials that the paper continues through `ℝᵐ` are not harmonic across it.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set
open scoped SchwartzMap

namespace ClassicalAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The functions `F_n` at negative arguments -/

/-- **`F_n(−v) = (−1)ⁿF_n(v)`**: the integrand `η^{n−1}(1 + η²)^{−(n+1)/2}` has the parity of
`n − 1`. -/
theorem upPotF_neg {n : ℕ} (hn : 1 ≤ n) (v : ℝ) : upPotF n (-v) = (-1) ^ n * upPotF n v := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := v)
    (fun η : ℝ => η ^ (n - 1) * (1 + η ^ 2) ^ (-((n : ℝ) + 1) / 2))
  have hf : ∀ x : ℝ, (-x) ^ (n - 1) * (1 + (-x) ^ 2) ^ (-((n : ℝ) + 1) / 2) =
      (-1) ^ (n - 1) * (x ^ (n - 1) * (1 + x ^ 2) ^ (-((n : ℝ) + 1) / 2)) := fun x => by
    rw [neg_pow, neg_sq]; ring
  simp only [hf, intervalIntegral.integral_const_mul, neg_zero] at h
  rw [upPotF, intervalIntegral.integral_symm, ← h, upPotF]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-- **`F_n(v) → (−1)ⁿF_n(+∞)`** as `v → −∞`. -/
theorem tendsto_upPotF_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (upPotF n) atBot (𝓝 ((-1) ^ n * upPotFInf n)) := by
  refine (((tendsto_upPotF_atTop hn).comp tendsto_neg_atBot_atTop).const_mul ((-1) ^ n)).congr
    fun v => ?_
  rw [Function.comp_apply, ← upPotF_neg hn, neg_neg]

/-! ## The potentials of the lower half space -/

/-- **The scalar potential of `ℝ₋^{m+1}`**: `A⁻_k(x̲, x₀) = (−1)ᵏA_k(x̲, −x₀)`. -/
def chainKernelALower (k : ℤ) (q : 𝔼 × ℝ) : ℂ := (-1 : ℂ) ^ k * chainKernelA k (q.1, -q.2)

/-- **The coordinates of the vector potential of `ℝ₋^{m+1}`**:
`B⁻_k⁽ʲ⁾(x̲, x₀) = (−1)^{k+1}B_k⁽ʲ⁾(x̲, −x₀)`. -/
def chainKernelBLower (k : ℤ) (j : Fin m) (q : 𝔼 × ℝ) : ℂ :=
  -((-1 : ℂ) ^ k * chainKernelB k j (q.1, -q.2))

/-! ## The `x₀`-derivative and its jump -/

/-- The `x₀`-derivative of a differentiable function is the derivative of its restriction to the
vertical line. -/
theorem fderiv_apply_time {f : 𝔼 × ℝ → ℂ} {q : 𝔼 × ℝ} (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ f q (0, 1) = deriv (fun s => f (q.1, s)) q.2 := by
  have hl : HasDerivAt (fun s : ℝ => ((q.1, s) : 𝔼 × ℝ)) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  have h := hf.hasFDerivAt.comp_hasDerivAt (x := q.2) (by simpa using hl)
  exact h.deriv.symm

/-- **A jump of the `x₀`-derivative across `ℝᵐ` excludes `C¹`**: if `∂_{x₀}G(x̲, t)` tends to
`Lp` as `t → 0+` and to `Lm ≠ Lp` as `t → 0−`, then `G` is not `C¹` on an open set containing
`(x̲, 0)`. -/
theorem not_contDiffOn_of_tendsto_fderiv_ne {G : 𝔼 × ℝ → ℂ} {U : Set (𝔼 × ℝ)} (hU : IsOpen U)
    {x : 𝔼} (hx : (x, 0) ∈ U) {Lp Lm : ℂ} (hne : Lp ≠ Lm)
    (hp : Tendsto (fun t => fderiv ℝ G (x, t) (0, 1)) (𝓝[>] 0) (𝓝 Lp))
    (hn : Tendsto (fun t => fderiv ℝ G (x, t) (0, 1)) (𝓝[<] 0) (𝓝 Lm)) :
    ¬ ContDiffOn ℝ 1 G U := by
  intro hG
  have hc : ContinuousOn (fun q => fderiv ℝ G q) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).1 (by simpa using hG)).2.2.continuousOn
  have hcx : ContinuousAt (fun t : ℝ => fderiv ℝ G (x, t) (0, 1)) 0 := by
    have h1 : ContinuousAt (fun q => fderiv ℝ G q) (x, 0) := hc.continuousAt (hU.mem_nhds hx)
    have h2 : ContinuousAt (fun t : ℝ => ((x, t) : 𝔼 × ℝ)) 0 :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact ((h1.comp (f := fun t : ℝ => ((x, t) : 𝔼 × ℝ)) h2).clm_apply continuousAt_const)
  exact hne (tendsto_nhds_unique (hcx.tendsto.mono_left nhdsWithin_le_nhds |>.congr' (by rfl))
    hp |>.symm.trans (tendsto_nhds_unique (hcx.tendsto.mono_left nhdsWithin_le_nhds) hn))

/-- `t ↦ −t` maps `0⁻` to `0⁺`: mathlib's `tendsto_neg_nhdsLT` at `0`. -/
theorem tendsto_neg_nhdsLT_zero : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
  simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))

theorem upPotFInf_pos (n : ℕ) (hn : 1 ≤ n) : 0 < upPotFInf n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold upPotFInf
  exact div_pos (mul_pos (Real.sqrt_pos.2 Real.pi_pos)
    (Real.Gamma_pos_of_pos (div_pos this two_pos))) (mul_pos two_pos (Real.Gamma_pos_of_pos
      (by positivity)))

theorem poissonConst_pos (m : ℕ) : 0 < poissonConst m := by
  unfold poissonConst
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos Real.pi_pos _)

/-! ## The pointwise limits `x₀ → 0+` off the origin -/

theorem tendsto_div_nhdsGT_zero_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => r / t) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hr

theorem tendsto_rpow_sq_add_boundary {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Tendsto (fun t : ℝ => (t ^ 2 + r ^ 2) ^ s) (𝓝[>] 0) (𝓝 ((r ^ 2) ^ s)) := by
  have h : ContinuousAt (fun t : ℝ => (t ^ 2 + r ^ 2) ^ s) 0 :=
    ((continuous_pow 2).add continuous_const).continuousAt.rpow_const (Or.inl (by positivity : (0 : ℝ) ^ 2 + r ^ 2 ≠ 0))
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

/-- **`A₀(x̲, x₀) → −(c_m/(m − 1))|x̲|^{1−m}`** as `x₀ → 0+`, `x̲ ≠ 0`. -/
theorem tendsto_chainKernelA_zero_boundary (hm : 2 ≤ m) {x : 𝔼} (hx : x ≠ 0) :
    Tendsto (fun t => chainKernelA 0 (x, t)) (𝓝[>] 0)
      (𝓝 ((-(poissonConst m / ((m : ℝ) - 1)) * (‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ)) := by
  refine (Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_rpow_sq_add_boundary (norm_pos_iff.2 hx) _).const_mul _) |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, chainKernelA_zero_eq hm ht]

/-- **`A₁(x̲, x₀) → (c_m/(m − 1))|x̲|^{2−m}F_{m−2}(+∞)`** as `x₀ → 0+`, `x̲ ≠ 0`. -/
theorem tendsto_chainKernelA_one_boundary (hm : 3 ≤ m) {x : 𝔼} (hx : x ≠ 0) :
    Tendsto (fun t => chainKernelA 1 (x, t)) (𝓝[>] 0)
      (𝓝 ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) * upPotFInf (m - 2) : ℝ) : ℂ)) := by
  refine (Complex.continuous_ofReal.tendsto _).comp (((tendsto_upPotF_atTop (by omega)).comp
    (tendsto_div_nhdsGT_zero_atTop (norm_pos_iff.2 hx))).const_mul _) |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, chainKernelA_one_eq hm ht hx]
  rfl

/-- **`B₀⁽ʲ⁾(x̲, x₀) → c_m(xⱼ/|x̲|^m)F_m(+∞)`** as `x₀ → 0+`, `x̲ ≠ 0`. -/
theorem tendsto_chainKernelB_zero_boundary (hm : 2 ≤ m) (j : Fin m) {x : 𝔼} (hx : x ≠ 0) :
    Tendsto (fun t => chainKernelB 0 j (x, t)) (𝓝[>] 0)
      (𝓝 ((poissonConst m * (x j / ‖x‖ ^ m) * upPotFInf m : ℝ) : ℂ)) := by
  refine (Complex.continuous_ofReal.tendsto _).comp (((tendsto_upPotF_atTop (by omega)).comp
    (tendsto_div_nhdsGT_zero_atTop (norm_pos_iff.2 hx))).const_mul _) |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, chainKernelB_zero_eq hm ht j hx]
  rfl

/-- **`B₁⁽ʲ⁾(x̲, x₀) → −(c_m/(m − 1))xⱼ|x̲|^{1−m}`** as `x₀ → 0+`, `x̲ ≠ 0`. -/
theorem tendsto_chainKernelB_one_boundary (hm : 3 ≤ m) (j : Fin m) {x : 𝔼} (hx : x ≠ 0) :
    Tendsto (fun t => chainKernelB 1 j (x, t)) (𝓝[>] 0)
      (𝓝 ((-(poissonConst m / ((m : ℝ) - 1) * x j * (‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2)) : ℝ) :
        ℂ)) := by
  have h1 : Tendsto (fun t : ℝ => poissonConst m * t * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t))
      (𝓝[>] 0) (𝓝 (poissonConst m * 0 * (x j / ‖x‖ ^ m) * upPotFInf m)) :=
    ((((tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul
      tendsto_const_nhds)).mul ((tendsto_upPotF_atTop (by omega)).comp
        (tendsto_div_nhdsGT_zero_atTop (norm_pos_iff.2 hx))))
  have h2 := (tendsto_rpow_sq_add_boundary (norm_pos_iff.2 hx) (-((m : ℝ) - 1) / 2)).const_mul
    (poissonConst m / ((m : ℝ) - 1) * x j)
  have h3 := (Complex.continuous_ofReal.tendsto _).comp (h1.sub h2)
  simp only [mul_zero, zero_mul, zero_sub] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, chainKernelB_one_eq hm ht j hx]

/-! ## The printed closed forms at `x₀ < 0` -/

/-- **(3.1) at `x₀ < 0`**: `c_m(xⱼ/|x̲|^m)F_m(|x̲|/x₀) = (−1)^m B₀⁽ʲ⁾(x̲, −x₀)`. -/
theorem formula_B_zero_neg (hm : 2 ≤ m) {t : ℝ} (ht : t < 0) (j : Fin m) {x : 𝔼} (hx : x ≠ 0) :
    ((poissonConst m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ) =
      (-1) ^ m * chainKernelB 0 j (x, -t) := by
  rw [chainKernelB_zero_eq hm (neg_pos.2 ht) j hx, div_neg, upPotF_neg (by omega)]
  push_cast
  rcases Nat.even_or_odd m with h | h <;> simp only [h.neg_one_pow] <;> ring

/-- **`A₁` at `x₀ < 0`**: `(c_m/(m − 1))|x̲|^{2−m}F_{m−2}(|x̲|/x₀) = (−1)^m A₁(x̲, −x₀)`. -/
theorem formula_A_one_neg (hm : 3 ≤ m) {t : ℝ} (ht : t < 0) {x : 𝔼} (hx : x ≠ 0) :
    ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) =
      (-1) ^ m * chainKernelA 1 (x, -t) := by
  rw [chainKernelA_one_eq hm (neg_pos.2 ht) hx, div_neg, upPotF_neg (by omega)]
  push_cast
  rcases Nat.even_or_odd m with h | h
  · simp only [h.neg_one_pow, ((Nat.even_sub (by omega)).2 (iff_of_true h even_two)).neg_one_pow]
    ring
  · simp only [h.neg_one_pow, ((Nat.odd_sub (by omega)).2 (iff_of_true h even_two)).neg_one_pow]
    ring

/-- **`A₂` at `x₀ < 0`, odd `m`**: the printed `(c_m/(m − 1))x₀|x̲|^{2−m}F_{m−2}(|x̲|/x₀) −
(c_m/((m − 1)(m − 3)))|x|^{3−m}` is `A₂(x̲, −x₀)`. -/
theorem formula_A_two_neg (hm : 4 ≤ m) (hodd : Odd m) {t : ℝ} (ht : t < 0) {x : 𝔼}
    (hx : x ≠ 0) :
    ((poissonConst m / ((m : ℝ) - 1) * t / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) -
      poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 3)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) :
        ℝ) : ℂ) = chainKernelA 2 (x, -t) := by
  rw [chainKernelA_two_eq hm (neg_pos.2 ht) hx, div_neg, upPotF_neg (by omega), neg_sq]
  rw [((Nat.odd_sub (by omega)).2 (iff_of_true hodd even_two)).neg_one_pow]
  push_cast
  ring

/-- **`B₁` at `x₀ < 0`, odd `m`**: `c_m x₀(xⱼ/|x̲|^m)F_m(|x̲|/x₀) − (c_m/(m − 1))xⱼ|x|^{1−m}` is
`B₁⁽ʲ⁾(x̲, −x₀)`. -/
theorem formula_B_one_neg (hm : 3 ≤ m) (hodd : Odd m) {t : ℝ} (ht : t < 0) (j : Fin m) {x : 𝔼}
    (hx : x ≠ 0) :
    ((poissonConst m * t * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) -
      poissonConst m / ((m : ℝ) - 1) * x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) =
      chainKernelB 1 j (x, -t) := by
  rw [chainKernelB_one_eq hm (neg_pos.2 ht) j hx, div_neg, upPotF_neg (by omega), neg_sq,
    hodd.neg_one_pow]
  push_cast
  ring

/-- **`B₂` at `x₀ < 0`, even `m`**: the printed form is `B₂⁽ʲ⁾(x̲, −x₀)`. -/
theorem formula_B_two_neg (hm : 4 ≤ m) (he : Even m) {t : ℝ} (ht : t < 0) (j : Fin m) {x : 𝔼}
    (hx : x ≠ 0) :
    ((poissonConst m / 2 * x j * (t ^ 2 + ‖x‖ ^ 2) / ‖x‖ ^ m * upPotF m (‖x‖ / t) -
      ((m : ℝ) - 3) / ((m : ℝ) - 1) * (poissonConst m / 2) * x j / ‖x‖ ^ (m - 2) *
        upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) = chainKernelB 2 j (x, -t) := by
  rw [chainKernelB_two_eq hm (neg_pos.2 ht) j hx, div_neg, upPotF_neg (by omega),
    upPotF_neg (by omega), neg_sq, he.neg_one_pow,
    ((Nat.even_sub (by omega)).2 (iff_of_true he even_two)).neg_one_pow]
  push_cast
  ring

/-! ## The jump of the `x₀`-derivative -/

theorem differentiableAt_chainKernelA {k : ℤ} (hk : k + 1 < m) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    DifferentiableAt ℝ (chainKernelA (m := m) k) q :=
  ((contDiffOn_halfSpaceExt (isPowerSymbol_chainSymbol hk).halfSpaceSymbol).differentiableOn
    (by norm_num)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)

theorem differentiableAt_chainKernelB {k : ℤ} (hk : k + 1 < m) (j : Fin m) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) : DifferentiableAt ℝ (chainKernelB (m := m) k j) q :=
  ((contDiffOn_halfSpaceExt (isPowerSymbol_chainSymbol_riesz hk j).halfSpaceSymbol).differentiableOn
    (by norm_num)).differentiableAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)

/-- **A function glued from `f` above and `g` below is not `C¹` across `ℝᵐ` at `(x̲, 0)`** when
`∂_{x₀}f`, `∂_{x₀}g` have distinct limits there. -/
theorem not_contDiffOn_of_glued {G f g : 𝔼 × ℝ → ℂ} {x : 𝔼} (hx : x ≠ 0)
    (hf : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → 0 < q.2 → G q = f q)
    (hg : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → q.2 < 0 → G q = g q)
    {Lp Lm : ℂ} (hne : Lp ≠ Lm)
    (hp : Tendsto (fun t => fderiv ℝ f (x, t) (0, 1)) (𝓝[>] 0) (𝓝 Lp))
    (hn : Tendsto (fun t => fderiv ℝ g (x, t) (0, 1)) (𝓝[<] 0) (𝓝 Lm)) :
    ¬ ContDiffOn ℝ 1 G {q | q ≠ 0} := by
  have hU : IsOpen {q : 𝔼 × ℝ | q ≠ 0} := isOpen_ne
  have hx0 : ((x, 0) : 𝔼 × ℝ) ∈ {q : 𝔼 × ℝ | q ≠ 0} := by simp [hx]
  have hS : ∀ {t : ℝ}, t ≠ 0 →
      {q : 𝔼 × ℝ | q.1 ≠ 0} ∩ {q : 𝔼 × ℝ | 0 < q.2 * t} ∈ 𝓝 (x, t) :=
    fun {t} ht => ((isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_lt
      continuous_const (continuous_snd.mul continuous_const))).mem_nhds ⟨hx, mul_self_pos.2 ht⟩
  refine not_contDiffOn_of_tendsto_fderiv_ne hU hx0 hne (hp.congr' ?_) (hn.congr' ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h : G =ᶠ[𝓝 (x, t)] f := by
      filter_upwards [hS ht.ne'] with q hq
      exact hf q hq.1 (by nlinarith [show 0 < q.2 * t from hq.2])
    rw [h.fderiv_eq]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    have h : G =ᶠ[𝓝 (x, t)] g := by
      filter_upwards [hS ht.ne] with q hq
      exact hg q hq.1 (by nlinarith [show 0 < q.2 * t from hq.2])
    rw [h.fderiv_eq]

/-- `∂_{x₀}A_k = A_{k−1}` at `x₀ > 0` as an `fderiv`. -/
theorem fderiv_chainKernelA_time (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {x : 𝔼} {t : ℝ}
    (ht : 0 < t) : fderiv ℝ (chainKernelA k) (x, t) (0, 1) = chainKernelA (k - 1) (x, t) := by
  rw [fderiv_apply_time (differentiableAt_chainKernelA hk ht)]
  exact (hasDerivAt_chainKernelA hm hk ht x).deriv

/-- `∂_{x₀}B_k = B_{k−1}` at `x₀ > 0` as an `fderiv`. -/
theorem fderiv_chainKernelB_time (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (j : Fin m) {x : 𝔼}
    {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (chainKernelB k j) (x, t) (0, 1) = chainKernelB (k - 1) j (x, t) := by
  rw [fderiv_apply_time (differentiableAt_chainKernelB hk j ht)]
  exact (hasDerivAt_chainKernelB hm hk ht j x).deriv

/-- `∂_{x₀}[A_k(x̲, −x₀)] = −A_{k−1}(x̲, −x₀)` at `x₀ < 0`. -/
theorem fderiv_chainKernelA_refl_time (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) {x : 𝔼} {t : ℝ}
    (ht : t < 0) :
    fderiv ℝ (fun q : 𝔼 × ℝ => chainKernelA k (q.1, -q.2)) (x, t) (0, 1) =
      -chainKernelA (k - 1) (x, -t) := by
  have hd : DifferentiableAt ℝ (fun q : 𝔼 × ℝ => chainKernelA k (q.1, -q.2)) (x, t) :=
    (differentiableAt_chainKernelA hk (q := (x, -t)) (by simpa using ht)).comp (x, t)
      (differentiableAt_fst.prodMk differentiableAt_snd.neg)
  rw [fderiv_apply_time hd]
  exact (by simpa [Function.comp_def] using ((hasDerivAt_chainKernelA hm hk (neg_pos.2 ht) x).scomp
    t (hasDerivAt_neg t)) : HasDerivAt (fun s => chainKernelA k (x, -s)) _ t).deriv

/-- `∂_{x₀}[B_k⁽ʲ⁾(x̲, −x₀)] = −B_{k−1}⁽ʲ⁾(x̲, −x₀)` at `x₀ < 0`. -/
theorem fderiv_chainKernelB_refl_time (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (j : Fin m) {x : 𝔼}
    {t : ℝ} (ht : t < 0) :
    fderiv ℝ (fun q : 𝔼 × ℝ => chainKernelB k j (q.1, -q.2)) (x, t) (0, 1) =
      -chainKernelB (k - 1) j (x, -t) := by
  have hd : DifferentiableAt ℝ (fun q : 𝔼 × ℝ => chainKernelB k j (q.1, -q.2)) (x, t) :=
    (differentiableAt_chainKernelB hk j (q := (x, -t)) (by simpa using ht)).comp (x, t)
      (differentiableAt_fst.prodMk differentiableAt_snd.neg)
  rw [fderiv_apply_time hd]
  exact (by simpa [Function.comp_def] using ((hasDerivAt_chainKernelB hm hk (neg_pos.2 ht) j
    x).scomp t (hasDerivAt_neg t)) : HasDerivAt (fun s => chainKernelB k j (x, -s)) _ t).deriv

/-! ## The printed continuations across `ℝᵐ` are not harmonic -/

theorem norm_single_one (j : Fin m) : ‖(EuclideanSpace.single j (1 : ℝ) : 𝔼)‖ = 1 := by
  simp

theorem single_one_apply_self (j : Fin m) : (EuclideanSpace.single j (1 : ℝ) : 𝔼) j = 1 := by
  simp

theorem single_one_ne_zero (j : Fin m) : (EuclideanSpace.single j (1 : ℝ) : 𝔼) ≠ 0 := by
  intro h
  have := norm_single_one j
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- **`A₁` glued from the printed closed forms is not `C¹` across `ℝᵐ`, even `m`**: the printed
`A₁(x₀, x̲) = (2/(m − 1))(1/σ_{m+1})|x̲|^{2−m}F_{m−2}(|x̲|/x₀)` is even in `x₀` for even `m`, and
`∂_{x₀}A₁ = A₀` jumps to `−A₀`. -/
theorem not_contDiffOn_A_one_even (hm : 4 ≤ m) (he : Even m) {G : 𝔼 × ℝ → ℂ}
    (hG : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m / ((m : ℝ) - 1) /
      ‖q.1‖ ^ (m - 2) * upPotF (m - 2) (‖q.1‖ / q.2) : ℝ) : ℂ)) :
    ¬ ContDiffOn ℝ 1 G {q | q ≠ 0} := by
  have hx := single_one_ne_zero (m := m) ⟨0, by omega⟩
  set x : 𝔼 := EuclideanSpace.single ⟨0, by omega⟩ 1
  set L : ℂ := ((-(poissonConst m / ((m : ℝ) - 1)) * (‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ)
  have hL : L ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    simp only [L, ne_eq, Complex.ofReal_eq_zero]
    exact mul_ne_zero (neg_ne_zero.2 (div_pos (poissonConst_pos m) (by linarith)).ne')
      (Real.rpow_pos_of_pos (by positivity) _).ne'
  refine not_contDiffOn_of_glued (f := chainKernelA 1)
    (g := fun q => chainKernelA 1 (q.1, -q.2)) hx
    (fun q h1 h2 => by rw [hG q h1 h2.ne', chainKernelA_one_eq (by omega) h2 h1])
    (fun q h1 h2 => by rw [hG q h1 h2.ne, formula_A_one_neg (by omega) h2 h1, he.neg_one_pow,
      one_mul])
    (mt CharZero.eq_neg_self_iff.mp hL) ?_ ?_
  · refine (tendsto_chainKernelA_zero_boundary (by omega) hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [fderiv_chainKernelA_time (by omega) (by omega) ht]; rfl
  · refine ((tendsto_chainKernelA_zero_boundary (by omega) hx).comp
      tendsto_neg_nhdsLT_zero).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [fderiv_chainKernelA_refl_time (by omega) (by omega) ht]; rfl

/-- **`A₂` is not `C¹` across `ℝᵐ`, odd `m`**: the printed closed form is even in `x₀`, and
`∂_{x₀}A₂ = A₁` jumps to `−A₁`, `A₁ → (1/σ_m)(1/(m − 2))|x̲|^{2−m} ≠ 0`. -/
theorem not_contDiffOn_A_two_odd (hm : 5 ≤ m) (hodd : Odd m) {G : 𝔼 × ℝ → ℂ}
    (hG : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m / ((m : ℝ) - 1) * q.2 /
      ‖q.1‖ ^ (m - 2) * upPotF (m - 2) (‖q.1‖ / q.2) - poissonConst m / (((m : ℝ) - 1) *
        ((m : ℝ) - 3)) * (q.2 ^ 2 + ‖q.1‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) : ℝ) : ℂ)) :
    ¬ ContDiffOn ℝ 1 G {q | q ≠ 0} := by
  have hx := single_one_ne_zero (m := m) ⟨0, by omega⟩
  set x : 𝔼 := EuclideanSpace.single ⟨0, by omega⟩ 1
  set L : ℂ := ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) * upPotFInf (m - 2) : ℝ) : ℂ)
  have hL : L ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    simp only [L, ne_eq, Complex.ofReal_eq_zero]
    exact (mul_pos (div_pos (div_pos (poissonConst_pos m) (by linarith))
      (pow_pos (norm_pos_iff.2 hx) _)) (upPotFInf_pos _ (by omega))).ne'
  refine not_contDiffOn_of_glued (f := chainKernelA 2)
    (g := fun q => chainKernelA 2 (q.1, -q.2)) hx
    (fun q h1 h2 => by rw [hG q h1 h2.ne', chainKernelA_two_eq (by omega) h2 h1])
    (fun q h1 h2 => by rw [hG q h1 h2.ne, formula_A_two_neg (by omega) hodd h2 h1])
    (mt CharZero.eq_neg_self_iff.mp hL) ?_ ?_
  · refine (tendsto_chainKernelA_one_boundary (by omega) hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [fderiv_chainKernelA_time (by omega) (by omega) ht]; rfl
  · refine ((tendsto_chainKernelA_one_boundary (by omega) hx).comp
      tendsto_neg_nhdsLT_zero).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [fderiv_chainKernelA_refl_time (by omega) (by omega) ht]; rfl

/-- **`B₁` is not `C¹` across `ℝᵐ`, odd `m`**: `B₁` is even in `x₀`, and `∂_{x₀}B₁ = B₀` jumps
to `−B₀`, `B₀ → (1/σ_m)x̲/|x̲|^m ≠ 0`. -/
theorem not_contDiffOn_B_one_odd (hm : 3 ≤ m) (hodd : Odd m) (j : Fin m) {G : 𝔼 × ℝ → ℂ}
    (hG : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m * q.2 * (q.1 j / ‖q.1‖ ^ m) *
      upPotF m (‖q.1‖ / q.2) - poissonConst m / ((m : ℝ) - 1) * q.1 j *
        (q.2 ^ 2 + ‖q.1‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ)) :
    ¬ ContDiffOn ℝ 1 G {q | q ≠ 0} := by
  have hx := single_one_ne_zero (m := m) j
  set x : 𝔼 := EuclideanSpace.single j 1
  set L : ℂ := ((poissonConst m * (x j / ‖x‖ ^ m) * upPotFInf m : ℝ) : ℂ)
  have hL : L ≠ 0 := by
    simp only [L, ne_eq, Complex.ofReal_eq_zero, x, norm_single_one, one_pow, div_one,
      single_one_apply_self, mul_one]
    exact (mul_pos (poissonConst_pos m) (upPotFInf_pos _ (by omega))).ne'
  refine not_contDiffOn_of_glued (f := chainKernelB 1 j)
    (g := fun q => chainKernelB 1 j (q.1, -q.2)) hx
    (fun q h1 h2 => by rw [hG q h1 h2.ne', chainKernelB_one_eq (by omega) h2 j h1])
    (fun q h1 h2 => by rw [hG q h1 h2.ne, formula_B_one_neg (by omega) hodd h2 j h1])
    (mt CharZero.eq_neg_self_iff.mp hL) ?_ ?_
  · refine (tendsto_chainKernelB_zero_boundary (by omega) j hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [fderiv_chainKernelB_time (by omega) (by omega) j ht]; rfl
  · refine ((tendsto_chainKernelB_zero_boundary (by omega) j hx).comp
      tendsto_neg_nhdsLT_zero).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [fderiv_chainKernelB_refl_time (by omega) (by omega) j ht]; rfl

/-- **`B₂` is not `C¹` across `ℝᵐ`, even `m`**: the printed closed form is even in `x₀` for even
`m`, and `∂_{x₀}B₂ = B₁` jumps to `−B₁`, `B₁ → −(2/σ_{m+1})(1/(m − 1))x̲/|x̲|^{m−1} ≠ 0`. -/
theorem not_contDiffOn_B_two_even (hm : 4 ≤ m) (he : Even m) (j : Fin m) {G : 𝔼 × ℝ → ℂ}
    (hG : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m / 2 * q.1 j *
      (q.2 ^ 2 + ‖q.1‖ ^ 2) / ‖q.1‖ ^ m * upPotF m (‖q.1‖ / q.2) - ((m : ℝ) - 3) / ((m : ℝ) - 1) *
        (poissonConst m / 2) * q.1 j / ‖q.1‖ ^ (m - 2) * upPotF (m - 2) (‖q.1‖ / q.2) : ℝ) : ℂ)) :
    ¬ ContDiffOn ℝ 1 G {q | q ≠ 0} := by
  have hx := single_one_ne_zero (m := m) j
  set x : 𝔼 := EuclideanSpace.single j 1
  set L : ℂ := ((-(poissonConst m / ((m : ℝ) - 1) * x j * (‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2)) : ℝ) :
    ℂ)
  have hL : L ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    simp only [L, ne_eq, Complex.ofReal_eq_zero, neg_eq_zero, x, norm_single_one,
      single_one_apply_self, mul_one, one_pow, Real.one_rpow]
    exact (div_pos (poissonConst_pos m) (by linarith)).ne'
  refine not_contDiffOn_of_glued (f := chainKernelB 2 j)
    (g := fun q => chainKernelB 2 j (q.1, -q.2)) hx
    (fun q h1 h2 => by rw [hG q h1 h2.ne', chainKernelB_two_eq (by omega) h2 j h1])
    (fun q h1 h2 => by rw [hG q h1 h2.ne, formula_B_two_neg (by omega) he h2 j h1])
    (mt CharZero.eq_neg_self_iff.mp hL) ?_ ?_
  · refine (tendsto_chainKernelB_one_boundary (by omega) j hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [fderiv_chainKernelB_time (by omega) (by omega) j ht]; rfl
  · refine ((tendsto_chainKernelB_one_boundary (by omega) j hx).comp
      tendsto_neg_nhdsLT_zero).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [fderiv_chainKernelB_refl_time (by omega) (by omega) j ht]; rfl

/-! ## The distributional limit of the printed `B₀` from below, and the jumps of the values -/

/-- `B_k⁽ʲ⁾(·, x₀) → b_k⁽ʲ⁾` in `𝓢'` as `x₀ → 0+`. -/
theorem tendsto_integral_chainKernelB {k : ℤ} (hk : k + 1 < m) (j : Fin m) (φ : 𝓢(𝔼, ℂ)) :
    Tendsto (fun t => ∫ x, chainKernelB k j (x, t) * φ x) (𝓝[>] 0)
      (𝓝 (chainDistB k 0 j φ)) := by
  have h := tendsto_integral_halfSpaceExt_mul (isPowerSymbol_chainSymbol_riesz hk j) φ
  have he : chainDistB (m := m) k 0 j =
      symbolDist fun ξ => chainSymbol k ξ * -rieszCoordSymbol j ξ := by
    simp only [chainDistB, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [he]
  exact h

/-- **The printed (3.1) from below**: `(2/σ_{m+1})(xⱼ/|x̲|^m)F_m(|x̲|/x₀) → (−1)^m b₀⁽ʲ⁾` in `𝓢'`
as `x₀ → 0−`. -/
theorem tendsto_integral_formula_B_zero_neg (hm : 2 ≤ m) (j : Fin m) (φ : 𝓢(𝔼, ℂ)) :
    Tendsto (fun t => ∫ x, ((poissonConst m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ) *
      φ x) (𝓝[<] 0) (𝓝 ((-1) ^ m * chainDistB 0 0 j φ)) := by
  refine (((tendsto_integral_chainKernelB (by omega) j φ).comp
    tendsto_neg_nhdsLT_zero).const_mul ((-1) ^ m)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  rw [Function.comp_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x = 0
  · simp [hx, chainKernelB_zero_point]
  · dsimp only
    rw [formula_B_zero_neg hm ht j hx]
    ring

/-- A function whose values have distinct limits from above and below at `(x̲, 0)` is not
continuous on an open set containing `(x̲, 0)`. -/
theorem not_continuousOn_of_tendsto_ne {G : 𝔼 × ℝ → ℂ} {U : Set (𝔼 × ℝ)} (hU : IsOpen U)
    {x : 𝔼} (hx : (x, 0) ∈ U) {Lp Lm : ℂ} (hne : Lp ≠ Lm)
    (hp : Tendsto (fun t => G (x, t)) (𝓝[>] 0) (𝓝 Lp))
    (hn : Tendsto (fun t => G (x, t)) (𝓝[<] 0) (𝓝 Lm)) : ¬ ContinuousOn G U := by
  intro hG
  have hcx : ContinuousAt (fun t : ℝ => G (x, t)) 0 :=
    (hG.continuousAt (hU.mem_nhds hx)).comp (f := fun t : ℝ => ((x, t) : 𝔼 × ℝ))
      (continuous_const.prodMk continuous_id).continuousAt
  exact hne ((tendsto_nhds_unique hp (hcx.tendsto.mono_left nhdsWithin_le_nhds)).trans
    (tendsto_nhds_unique (hcx.tendsto.mono_left nhdsWithin_le_nhds) hn))

/-- **For odd `m`, (3.1) cannot be continued across `ℝᵐ`**: the printed `B₀⁽ʲ⁾` tends to
`±(1/σ_m)xⱼ/|x̲|^m` from above and below. -/
theorem not_continuousOn_formula_B_zero_odd (hm : 2 ≤ m) (hodd : Odd m) (j : Fin m)
    {G : 𝔼 × ℝ → ℂ} (hG : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q =
      ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) :
    ¬ ContinuousOn G {q | q ≠ 0} := by
  have hx := single_one_ne_zero (m := m) j
  set x : 𝔼 := EuclideanSpace.single j 1
  set L : ℂ := ((poissonConst m * (x j / ‖x‖ ^ m) * upPotFInf m : ℝ) : ℂ)
  have hL : L ≠ 0 := by
    simp only [L, ne_eq, Complex.ofReal_eq_zero, x, norm_single_one, one_pow, div_one,
      single_one_apply_self, mul_one]
    exact (mul_pos (poissonConst_pos m) (upPotFInf_pos _ (by omega))).ne'
  refine not_continuousOn_of_tendsto_ne isOpen_ne (x := x) (by simp [hx])
    (mt CharZero.eq_neg_self_iff.mp hL) ?_ ?_
  · refine (tendsto_chainKernelB_zero_boundary hm j hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hG _ hx ht.ne', chainKernelB_zero_eq hm ht j hx]
  · refine ((tendsto_chainKernelB_zero_boundary hm j hx).comp
      tendsto_neg_nhdsLT_zero).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [hG _ hx ht.ne, formula_B_zero_neg hm ht j hx, hodd.neg_one_pow, neg_one_mul]
    rfl

/-- **For odd `m`, `A₁` cannot be continued across `ℝᵐ`**: the printed `A₁` tends to
`±(1/σ_m)(1/(m − 2))|x̲|^{2−m}` from above and below. -/
theorem not_continuousOn_formula_A_one_odd (hm : 3 ≤ m) (hodd : Odd m) {G : 𝔼 × ℝ → ℂ}
    (hG : ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m / ((m : ℝ) - 1) /
      ‖q.1‖ ^ (m - 2) * upPotF (m - 2) (‖q.1‖ / q.2) : ℝ) : ℂ)) :
    ¬ ContinuousOn G {q | q ≠ 0} := by
  have hx := single_one_ne_zero (m := m) ⟨0, by omega⟩
  set x : 𝔼 := EuclideanSpace.single ⟨0, by omega⟩ 1
  set L : ℂ := ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) * upPotFInf (m - 2) : ℝ) : ℂ)
  have hL : L ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    simp only [L, ne_eq, Complex.ofReal_eq_zero]
    exact (mul_pos (div_pos (div_pos (poissonConst_pos m) (by linarith))
      (pow_pos (norm_pos_iff.2 hx) _)) (upPotFInf_pos _ (by omega))).ne'
  refine not_continuousOn_of_tendsto_ne isOpen_ne (x := x) (by simp [hx])
    (mt CharZero.eq_neg_self_iff.mp hL) ?_ ?_
  · refine (tendsto_chainKernelA_one_boundary hm hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hG _ hx ht.ne', chainKernelA_one_eq hm ht hx]
  · refine ((tendsto_chainKernelA_one_boundary hm hx).comp
      tendsto_neg_nhdsLT_zero).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    rw [hG _ hx ht.ne, formula_A_one_neg hm ht hx, hodd.neg_one_pow, neg_one_mul]
    rfl

/-! ## The printed potentials at `x₀ < 0` for odd `m` are those of the chain -/

/-- `c_m F_m(+∞) = 1/σ_m`, `σ_m = 2π^{m/2}/Γ(m/2)`. -/
theorem poissonConst_mul_upPotFInf (hm : 1 ≤ m) :
    poissonConst m * upPotFInf m = 1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / 2 by positivity)
  have hG' := Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) / 2 by positivity)
  have hp : π ^ (((m : ℝ) + 1) / 2) = π ^ ((m : ℝ) / 2) * Real.sqrt π := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; ring_nf
  have := Real.rpow_pos_of_pos Real.pi_pos ((m : ℝ) / 2)
  have := Real.sqrt_pos.2 Real.pi_pos
  unfold poissonConst upPotFInf
  rw [hp]
  field_simp

/-- **The pointwise limit of (3.1) from below**: `(2/σ_{m+1})(xⱼ/|x̲|^m)F_m(|x̲|/x₀) →
(−1)^m(1/σ_m)xⱼ/|x̲|^m` as `x₀ → 0−`, `x̲ ≠ 0`. -/
theorem tendsto_formula_B_zero_neg_boundary (hm : 2 ≤ m) (j : Fin m) {x : 𝔼} (hx : x ≠ 0) :
    Tendsto (fun t => ((poissonConst m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ))
      (𝓝[<] 0) (𝓝 (((-1) ^ m * (1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) *
        (x j / ‖x‖ ^ m) : ℝ) : ℂ)) := by
  have h := (((tendsto_chainKernelB_zero_boundary hm j hx).comp
    tendsto_neg_nhdsLT_zero).const_mul ((-1) ^ m))
  rw [show (poissonConst m * (x j / ‖x‖ ^ m) * upPotFInf m) =
    (1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) * (x j / ‖x‖ ^ m) by
      rw [← poissonConst_mul_upPotFInf (by omega)]; ring] at h
  refine (h.congr' ?_).trans (by push_cast; ring_nf; rfl)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  rw [Function.comp_apply, formula_B_zero_neg hm ht j hx]

/-- **The pointwise limit of `B₀` from above**: `B₀⁽ʲ⁾ → (1/σ_m)xⱼ/|x̲|^m` as `x₀ → 0+`. -/
theorem tendsto_chainKernelB_zero_boundary' (hm : 2 ≤ m) (j : Fin m) {x : 𝔼} (hx : x ≠ 0) :
    Tendsto (fun t => chainKernelB 0 j (x, t)) (𝓝[>] 0)
      (𝓝 ((1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (x j / ‖x‖ ^ m) : ℝ) :
        ℂ)) := by
  have h := tendsto_chainKernelB_zero_boundary hm j hx
  rwa [show poissonConst m * (x j / ‖x‖ ^ m) * upPotFInf m =
    1 / (2 * π ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (x j / ‖x‖ ^ m) by
      rw [← poissonConst_mul_upPotFInf (by omega)]; ring] at h

/-- **`A₁` at `x₀ < 0`, odd `m`**: the printed form is `A⁻₁`. -/
theorem formula_A_one_neg_odd (hm : 3 ≤ m) (hodd : Odd m) {t : ℝ} (ht : t < 0) {x : 𝔼}
    (hx : x ≠ 0) :
    ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) =
      chainKernelALower 1 (x, t) := by
  rw [formula_A_one_neg hm ht hx, hodd.neg_one_pow, chainKernelALower, zpow_one]

/-- **`B₁` at `x₀ < 0`, odd `m`**: the printed form (with `|x|^{m−1}`) is `B⁻₁`. -/
theorem formula_B_one_neg_odd (hm : 3 ≤ m) (hodd : Odd m) {t : ℝ} (ht : t < 0) (j : Fin m)
    {x : 𝔼} (hx : x ≠ 0) :
    ((poissonConst m * t * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) -
      poissonConst m / ((m : ℝ) - 1) * x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) =
      chainKernelBLower 1 j (x, t) := by
  rw [formula_B_one_neg hm hodd ht j hx, chainKernelBLower, zpow_one]; ring

/-- **`A₂` at `x₀ < 0`, odd `m`**: the printed form is `A⁻₂`. -/
theorem formula_A_two_neg_odd (hm : 4 ≤ m) (hodd : Odd m) {t : ℝ} (ht : t < 0) {x : 𝔼}
    (hx : x ≠ 0) :
    ((poissonConst m / ((m : ℝ) - 1) * t / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) -
      poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 3)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) :
        ℝ) : ℂ) = chainKernelALower 2 (x, t) := by
  rw [formula_A_two_neg hm hodd ht hx, chainKernelALower]; norm_num

/-- **The printed `B₁` of §3.4, with `r^{m−1}` for `|x|^{m−1}`, is not `B₁`**: at `x₀ > 0`,
`x̲ = eⱼ` the two differ by `(c_m/(m − 1))(1 − (1 + x₀²)^{−(m−1)/2}) ≠ 0`. -/
theorem formula_B_one_printed_ne (hm : 3 ≤ m) (j : Fin m) :
    ¬ ∀ q : 𝔼 × ℝ, q.1 ≠ 0 → 0 < q.2 → chainKernelB 1 j q =
      ((poissonConst m * q.2 * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) -
        poissonConst m / ((m : ℝ) - 1) * (q.1 j / ‖q.1‖ ^ (m - 1)) : ℝ) : ℂ) := by
  intro h
  have hx := single_one_ne_zero (m := m) j
  have h1 := h (EuclideanSpace.single j 1, 1) hx one_pos
  rw [chainKernelB_one_eq hm one_pos j hx] at h1
  simp only [norm_single_one, single_one_apply_self, one_pow, one_div, Complex.ofReal_inj,
    inv_one, mul_one] at h1
  have h1' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlt : ((1 : ℝ) + 1) ^ (-((m : ℝ) - 1) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpos := div_pos (poissonConst_pos m) hm1
  nlinarith [mul_lt_mul_of_pos_left hlt hpos]

end ClassicalAnalysis
