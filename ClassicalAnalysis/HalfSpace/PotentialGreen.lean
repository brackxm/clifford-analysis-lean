/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PotentialReflection
public import ClassicalAnalysis.PotentialTheory.DiracPowerFundamental

/-!
# Green's function of `ℝ^{m+1}` and its conjugate in the upper half space

[BDeBDeS11, §§3, 5]. Green's function `K = −(1/(m − 1))(1/σ_{m+1})|x|^{1−m}` of `ℝ^{m+1}`,
`σ_{m+1} = 2/c_m` (`poissonConst`), is half the potential `A₀` of [BDeBDeS14]'s chain
(`chainKernelA_zero_eq`), and its conjugate harmonic `L` half of `B₀`. Here, Clifford-free:

* `integral_greenKernel_mul_laplacian` — `Δ_{m+1}K = δ` on `ℝ^{m+1}`, `m ≥ 2`, read off Newton's
  kernel (`integral_newtonKernel_mul_laplacian`);
* `upPotFt_eq_hypergeometric` — `F̃_n(u) = u ₂F₁(1/2, (n + 1)/2; 3/2; −u²)` on `[0, 1)`;
  `chainKernelB_zero_eq_upPotFt` — `B₀ = c_m(xⱼ/|x̲|^m)(F_m(+∞) − F̃_m(x₀/|x̲|))`;
* `continuousAt_chainKernelA_fst`, `continuousAt_chainKernelB_fst` — the potentials are continuous
  in `x̲` at fixed `x₀ > 0`; `tendsto_mul_upPotF_div_nhdsNE`, `tendsto_div_pow_mul_upPotF_nhdsNE`,
  `tendsto_B_one_closedForm_nhdsNE` — the closed forms of `L`, `A₁`, `B₁` extend continuously to
  `x̲ = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Module
open scoped SchwartzMap Laplacian

namespace ClassicalAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## Green's function of `ℝ^{m+1}` -/

/-- **Green's function of `ℝ^{m+1}`**: `Δ(−(c_m/2)(1/(m − 1))|y|^{1−m}) = δ`, `c_m = 2/σ_{m+1}`,
i.e.
`∫ −(c_m/2)(1/(m − 1))|y|^{1−m} Δφ = φ(0)`, `m ≥ 2`. -/
theorem integral_greenKernel_mul_laplacian (hm : 2 ≤ m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    ∫ y, ((-(poissonConst m / 2 / ((m : ℝ) - 1)) * ‖y‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) * (Δ φ) y =
      φ 0 := by
  have h := integral_newtonKernel_mul_laplacian (V := EuclideanSpace ℝ (Fin (m + 1)))
    (by rw [finrank_euclideanSpace_fin]; omega) φ
  rw [finrank_euclideanSpace_fin] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  congr 1
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hx : (0 : ℝ) < ((m : ℝ) - 1) / 2 := by linarith
  have hG : Real.Gamma (((m : ℝ) + 1) / 2) = ((m : ℝ) - 1) / 2 * Real.Gamma (((m : ℝ) - 1) / 2) :=
      by
    rw [← Real.Gamma_add_one hx.ne']; ring_nf
  have hG' : Complex.Gamma (((m + 1 : ℕ) : ℂ) / 2 - 1) = (Real.Gamma (((m : ℝ) - 1) / 2) : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; push_cast; ring
  have hp : (π : ℂ) ^ (((m + 1 : ℕ) : ℂ) / 2) = ((π ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow pi_pos.le]; congr 1; push_cast; ring
  have hy : (‖y‖ : ℂ) ^ (2 - ((m + 1 : ℕ) : ℂ)) = ((‖y‖ ^ (1 - (m : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (norm_nonneg y)]; congr 1; push_cast; ring
  have := Real.Gamma_pos_of_pos hx
  have := Real.rpow_pos_of_pos pi_pos (((m : ℝ) + 1) / 2)
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have key : -(poissonConst m / 2 / ((m : ℝ) - 1)) =
      -(Real.Gamma (((m : ℝ) - 1) / 2) / (4 * π ^ (((m : ℝ) + 1) / 2))) := by
    rw [poissonConst, hG]; field_simp; ring
  rw [hG', hp, hy, key]
  push_cast
  ring

/-! ## `F̃_n` and the conjugate of Green's function -/

/-- **`F̃_n(u) = u ₂F₁(1/2, (n + 1)/2; 3/2; −u²)`** for `0 ≤ u < 1`: the binomial series of
`(1 + ζ²)^{−(n+1)/2}` integrated term by term. -/
theorem upPotFt_eq_hypergeometric (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    upPotFt n u = u * ordinaryHypergeometric (1 / 2 : ℝ) (((n : ℝ) + 1) / 2) (3 / 2) (-u ^ 2) := by
  have h := integral_pow_mul_one_add_mul_sq_rpow (m := 1) le_rfl (((n : ℝ) + 1) / 2) 1 hu
    (by rw [abs_one, one_mul]; nlinarith)
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one, Nat.cast_one, div_one] at h
  rw [upPotFt, show (-((n : ℝ) + 1) / 2) = -(((n : ℝ) + 1) / 2) by ring, h, ordinaryHypergeometric,
    ordinaryHypergeometricSeries_symm, ← ordinaryHypergeometric]
  norm_num

/-- **`B₀ = c_m(xⱼ/|x̲|^m)(F_m(+∞) − F̃_m(x₀/|x̲|))`**, `m ≥ 2`, `x̲ ≠ 0`. -/
theorem chainKernelB_zero_eq_upPotFt (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m) {x : 𝔼}
    (hx : x ≠ 0) :
    chainKernelB 0 j (x, t) =
      ((poissonConst m * (x j / ‖x‖ ^ m) * (upPotFInf m - upPotFt m (t / ‖x‖)) : ℝ) : ℂ) := by
  rw [chainKernelB_zero_eq hm ht j hx, upPotFt_eq (by omega) (div_pos ht (norm_pos_iff.2 hx)),
    one_div_div, sub_sub_cancel]

/-! ## The closed forms at `x̲ = 0` -/

/-- `A_k` is continuous in `x̲` at fixed `x₀ > 0`. -/
theorem continuousAt_chainKernelA_fst {k : ℤ} (hk : k + 1 < m) {t : ℝ} (ht : 0 < t) (x : 𝔼) :
    ContinuousAt (fun y : 𝔼 => chainKernelA k (y, t)) x :=
  ((contDiffOn_halfSpaceExt (isPowerSymbol_chainSymbol hk).halfSpaceSymbol).continuousOn
    |>.continuousAt ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)).comp
    (Continuous.prodMk_left t).continuousAt

/-- `B_k⁽ʲ⁾` is continuous in `x̲` at fixed `x₀ > 0`. -/
theorem continuousAt_chainKernelB_fst {k : ℤ} (hk : k + 1 < m) (j : Fin m) {t : ℝ} (ht : 0 < t)
    (x : 𝔼) : ContinuousAt (fun y : 𝔼 => chainKernelB k j (y, t)) x :=
  ((contDiffOn_halfSpaceExt (isPowerSymbol_chainSymbol_riesz hk j).halfSpaceSymbol).continuousOn
    |>.continuousAt ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)).comp
    (Continuous.prodMk_left t).continuousAt

/-- **`c(xⱼ/|x̲|^n)F_n(|x̲|/x₀) → 0` as `x̲ → 0`**, `x₀ > 0`, `n ≥ 1`: the closed form of the
conjugate `L` of Green's function extends by `0` to `x̲ = 0`. -/
theorem tendsto_mul_upPotF_div_nhdsNE {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {t : ℝ} (ht : 0 < t)
    (j : Fin n) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin n) => c * (x j / ‖x‖ ^ n) * upPotF n (‖x‖ / t))
      (𝓝[≠] 0) (𝓝 0) := by
  have hb : Tendsto (fun x : EuclideanSpace ℝ (Fin n) => |c| * (‖x‖ / (n * t ^ n))) (𝓝[≠] 0)
      (𝓝 0) := by
    have h := ((continuous_norm.div_const ((n : ℝ) * t ^ n)).const_mul |c|).tendsto
      (0 : EuclideanSpace ℝ (Fin n))
    simp only [norm_zero, zero_div, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ha : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h0, h1⟩ := upPotF_le hn (div_nonneg ha.le ht.le)
  have hxj : |x j| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos ha n), abs_of_nonneg h0,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  calc |x j| / ‖x‖ ^ n * upPotF n (‖x‖ / t) ≤ ‖x‖ / ‖x‖ ^ n * ((‖x‖ / t) ^ n / n) :=
        mul_le_mul (div_le_div_of_nonneg_right hxj (pow_pos ha n).le) h1 h0 (by positivity)
    _ = ‖x‖ / (n * t ^ n) := by
        rw [div_pow]; field_simp

/-- **`c|x̲|^{2−m}F_{m−2}(|x̲|/x₀) → c/((m − 2)x₀^{m−2})` as `x̲ → 0`**, `m ≥ 3`: the closed form
of `A₁` extends continuously to `x̲ = 0`, read off the continuity of `A₁` and its value there. -/
theorem tendsto_div_pow_mul_upPotF_nhdsNE (hm : 3 ≤ m) (c : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : 𝔼 => c / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t)) (𝓝[≠] 0)
      (𝓝 (c / (((m : ℝ) - 2) * t ^ (m - 2)))) := by
  have hm1 : (1 : ℝ) < m := by norm_cast; omega
  have hm2 : (2 : ℝ) < m := by norm_cast
  have hc0 : 0 < poissonConst m / ((m : ℝ) - 1) := div_pos (by
    unfold poissonConst
    exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.rpow_pos_of_pos pi_pos _))
    (by linarith)
  have hA := (continuousAt_chainKernelA_fst (k := 1) (m := m) (by omega) ht 0).tendsto
  rw [chainKernelA_one_zero hm ht] at hA
  have hA' : Tendsto (fun x : 𝔼 => Complex.re (chainKernelA 1 (x, t))) (𝓝[≠] 0)
      (𝓝 (poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (t ^ (m - 2))⁻¹)) := by
    have h := (Complex.continuous_re.tendsto _).comp
      (hA.mono_left (nhdsWithin_le_nhds (s := {(0 : 𝔼)}ᶜ)))
    rwa [Complex.ofReal_re] at h
  have he : (fun x : 𝔼 => Complex.re (chainKernelA 1 (x, t))) =ᶠ[𝓝[≠] 0]
      fun x => poissonConst m / ((m : ℝ) - 1) * (1 / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [chainKernelA_one_eq hm ht hx, Complex.ofReal_re]
    ring
  have h := ((hA'.congr' he).const_mul (c / (poissonConst m / ((m : ℝ) - 1))))
  convert h using 1
  · funext x
    field_simp
  · congr 1
    field_simp

/-- **The closed form of `B₁` extends by `0` to `x̲ = 0`**: `c x₀(xⱼ/|x̲|^m)F_m(|x̲|/x₀) −
c′xⱼ|x|^{1−m} → 0` as `x̲ → 0`, `|x|² = x₀² + |x̲|²`, `m ≥ 1`. -/
theorem tendsto_B_one_closedForm_nhdsNE (hm : 1 ≤ m) (c c' : ℝ) {t : ℝ} (ht : 0 < t)
    (j : Fin m) :
    Tendsto (fun x : 𝔼 => c * t * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) -
      c' * x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := tendsto_mul_upPotF_div_nhdsNE hm (c * t) ht j
  have hcont : Continuous fun x : 𝔼 => c' * x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) :=
    (continuous_const.mul ((EuclideanSpace.proj j).continuous)).mul
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
        Or.inl (by positivity : (0 : ℝ) < t ^ 2 + ‖x‖ ^ 2).ne')
  have h2 := (hcont.tendsto (0 : 𝔼)).mono_left (nhdsWithin_le_nhds (s := {(0 : 𝔼)}ᶜ))
  simp only [PiLp.zero_apply, mul_zero, zero_mul] at h2
  simpa using h1.sub h2

end ClassicalAnalysis
