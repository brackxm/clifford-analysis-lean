/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKAppell
public import CliffordAnalysis.CKSmooth.AxialUniqueness
public import CliffordAnalysis.Axial.FueterSceHolomorphic
public import CliffordAnalysis.CKSmooth.GeneralizedCKPlaneWave

/-!
# The Fueter–Sce map is a multiple of the generalized CK extension of `f⁽ⁿ⁻¹⁾`

[DDG23, Theorem 4.2, pp. 9–10]: for `n = 2m + 1` odd and `f` intrinsic holomorphic,

`Δ_{n+1}ᵐ [f(x₀ + x)] = γ_m GCK[f⁽²ᵐ⁾]`,   `γ_m = (−4)ᵐ (m!)²/(2m)! = (−1)ᵐ (2m)!!/(2m − 1)!!`,

near every point of the axis (`eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic`,
`fueterSceConst_eq`); with the plane wave decomposition of `GCK` this is the source's Theorem 5.3
for odd `n`, `σ Δᵐ [f(x₀ + x)] = γ_m ∫ f⁽²ᵐ⁾(x₀ + ⟨x, ω⟩ ω) dσ(ω)`
(`integral_planeWave_eq_smoothCKLaplacian_iterate_holomorphic`).

The slice function of `f` is `a(x₀, |x|²) + x b(x₀, |x|²)` with `(a, b)` solving the axial
Cauchy–Riemann system of weight `1` (`Axial/FueterSceHolomorphic.lean`), and
`Δᵐ (a + x b) = 4ᵐ m! (∂_sᵐ a + x ∂_sᵐ b)` (`smoothCKLaplacian_iterate_smoothAxial_eqOn_odd`) is
axial monogenic. Its values on the axis follow from the system: `∂ₜ² a = −2 ∂_s a − 4s ∂_s² a`,
so `∂ₜ² ∂_sʲ a = −(4j + 2) ∂_s^{j+1} a − 4s ∂_s^{j+2} a`
(`axialTimeDeriv_two_axialRadialDeriv_iterate`), and on `s = 0`
`∂_sʲ a(t, 0) = (−1)ʲ Re f⁽²ʲ⁾(t)/∏_{i<j}(4i + 2)` (`axialRadialDeriv_iterate_holA_axis`), as
`a(t, 0) = Re f(t)`. So the values are `γ_m f⁽²ᵐ⁾`, and an axial monogenic function is the
generalized CK extension of its values on the axis (`eqOn_generalizedCKAnalytic_of_axial`).

The source's first equality is in `((1/r) ∂_r)ᵐ α`, `α(x₀, r) = Re f(x₀ + ir) = a(x₀, r²)`: off
`r = 0`, `((1/r)∂_r)ʲ α = 2ʲ ∂_sʲ a(x₀, r²)` (`iterate_inv_mul_deriv_holRe`), so the limit at
`r → 0` is `2ᵐ ∂_sᵐ a(x₀, 0)` and `(2m)!! = 2ᵐ m!` turns `γ_m GCK[f⁽²ᵐ⁾]` into
`(2m)!! GCK[lim ((1/r)∂_r)ᵐ α]` (`exists_tendsto_iterate_inv_mul_deriv_holRe_eqOn`).

The source proves the theorem through Lemma 4.1 on `((1/r) ∂_r)ᵏ`; Theorem 4.7 for even `n`,
from the values of Theorem 4.4, is `GeneralizedPower/FueterSceQianGeneralizedCK.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Complex ComplexConjugate
open scoped ContDiff Nat

namespace CliffordAnalysis

/-! ## The axial Cauchy–Riemann system on the axis -/

section CauchyRiemann

variable {W : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}

/-- `∂ₜ² a = −2 ∂_s a − 4s ∂_s² a` for a pair solving the axial Cauchy–Riemann system of
weight `1`. -/
theorem axialTimeDeriv_two_of_cauchyRiemann (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W)
    (hb : ContDiffOn ℝ ∞ b W)
    (h₀ : ∀ q ∈ W, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ W, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) {q : ℝ × ℝ} (hq : q ∈ W) :
    axialTimeDeriv (axialTimeDeriv a) q =
      -2 * axialRadialDeriv a q - 4 * q.2 * axialRadialDeriv (axialRadialDeriv a) q := by
  have hbd : DifferentiableAt ℝ b q := (hb.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have hbs : ContDiffOn ℝ ∞ (axialRadialDeriv b) W :=
    contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hW 1
  have hbsd : DifferentiableAt ℝ (axialRadialDeriv b) q :=
    (hbs.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have has : ContDiffOn ℝ ∞ (axialRadialDeriv a) W :=
    contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hW 1
  have hasd : DifferentiableAt ℝ (axialRadialDeriv a) q :=
    (has.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  -- `∂ₜ a = 1 · b + 2s ∂_s b` near `q`
  have e₀ : axialTimeDeriv a =ᶠ[𝓝 q] fun q => 1 * b q + 2 * q.2 * axialRadialDeriv b q := by
    filter_upwards [hW.mem_nhds hq] with q' hq'
    rw [h₀ q' hq', one_mul]
  rw [(axialTimeDeriv_eventuallyEq e₀).eq_of_nhds, axialTimeDeriv_weighted_apply hbd hbsd, one_mul]
  -- `∂ₜ ∂_s b = ∂_s ∂ₜ b = −2 ∂_s² a`
  have hcl : axialTimeDeriv (axialRadialDeriv b) q = axialRadialDeriv (axialTimeDeriv b) q :=
    axialTimeDeriv_axialRadialDeriv_iterate hW hb 1 hq
  have e₁ : axialTimeDeriv b =ᶠ[𝓝 q] fun q => -2 * axialRadialDeriv a q := by
    filter_upwards [hW.mem_nhds hq] with q' hq'
    rw [h₁ q' hq']; ring
  rw [hcl, (axialRadialDeriv_eventuallyEq e₁).eq_of_nhds, axialRadialDeriv_const_mul_apply hasd,
    h₁ q hq]
  ring

/-- `∂_s (c f + d s g) = c ∂_s f + d (g + s ∂_s g)`. -/
theorem axialRadialDeriv_comb_apply {f g : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (c d : ℝ) :
    axialRadialDeriv (fun q => c * f q + d * (q.2 * g q)) q =
      c * axialRadialDeriv f q + d * (g q + q.2 * axialRadialDeriv g q) := by
  have h := ((hf.hasFDerivAt.const_mul c).add
    (((hasFDerivAt_snd (p := q)).mul hg.hasFDerivAt).const_mul d))
  have h' : HasFDerivAt (fun q : ℝ × ℝ => c * f q + d * (q.2 * g q)) _ q := h
  simp only [axialRadialDeriv]
  rw [h'.fderiv]
  simp
  ring

/-- **The recursion of the radial derivatives**:
`∂ₜ² ∂_sʲ a = −(4j + 2) ∂_s^{j+1} a − 4s ∂_s^{j+2} a`. -/
theorem axialTimeDeriv_two_axialRadialDeriv_iterate (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W)
    (hb : ContDiffOn ℝ ∞ b W)
    (h₀ : ∀ q ∈ W, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ W, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) (j : ℕ) :
    EqOn (axialTimeDeriv (axialTimeDeriv (axialRadialDeriv^[j] a)))
      (fun q => -(4 * j + 2) * axialRadialDeriv^[j + 1] a q -
        4 * q.2 * axialRadialDeriv^[j + 2] a q) W := by
  have hit : ∀ k, ContDiffOn ℝ ∞ (axialRadialDeriv^[k] a) W := fun k =>
    contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hW k
  have hd : ∀ k, ∀ q ∈ W, DifferentiableAt ℝ (axialRadialDeriv^[k] a) q := fun k q hq =>
    ((hit k).contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)
  have hsucc : ∀ k, axialRadialDeriv^[k + 1] a = axialRadialDeriv (axialRadialDeriv^[k] a) :=
    fun k => Function.iterate_succ_apply' _ _ _
  induction j with
  | zero =>
    intro q hq
    have e1 : axialRadialDeriv^[0 + 1] a = axialRadialDeriv a := rfl
    have e2 : axialRadialDeriv^[0 + 2] a = axialRadialDeriv (axialRadialDeriv a) := rfl
    rw [Function.iterate_zero, id, axialTimeDeriv_two_of_cauchyRiemann hW ha hb h₀ h₁ hq, e1, e2]
    push_cast
    ring
  | succ j ih =>
    intro q hq
    set g := axialRadialDeriv^[j] a
    have hg : ContDiffOn ℝ ∞ g W := hit j
    have hgt : ContDiffOn ℝ ∞ (axialTimeDeriv g) W := contDiffOn_axialTimeDeriv_of_isOpen hg hW
    -- Clairaut: `∂ₜ² ∂_s g = ∂_s ∂ₜ² g`
    have hc₁ : EqOn (axialTimeDeriv (axialRadialDeriv g)) (axialRadialDeriv (axialTimeDeriv g)) W :=
      axialTimeDeriv_axialRadialDeriv_iterate hW hg 1
    have hc₂ : EqOn (axialTimeDeriv (axialRadialDeriv (axialTimeDeriv g)))
        (axialRadialDeriv (axialTimeDeriv (axialTimeDeriv g))) W :=
      axialTimeDeriv_axialRadialDeriv_iterate hW hgt 1
    rw [hsucc j, axialTimeDeriv_eqOn hW hc₁ hq, hc₂ hq, axialRadialDeriv_eqOn hW ih hq]
    -- differentiate the identity at `j`
    have hd1 := hd (j + 1) q hq
    have hd2 := hd (j + 2) q hq
    have e : (fun q : ℝ × ℝ => -(4 * (j : ℝ) + 2) * axialRadialDeriv^[j + 1] a q -
        4 * q.2 * axialRadialDeriv^[j + 2] a q) =
        fun q => (-(4 * (j : ℝ) + 2)) * axialRadialDeriv^[j + 1] a q +
          (-4) * (q.2 * axialRadialDeriv^[j + 2] a q) := by
      funext q; ring
    rw [e, axialRadialDeriv_comb_apply hd1 hd2, ← hsucc (j + 1), ← hsucc (j + 2)]
    push_cast
    ring

end CauchyRiemann

/-! ## Values on the axis -/

section Axis

variable {W : Set (ℝ × ℝ)} {a b g : ℝ × ℝ → ℝ}

/-- `∂ₜ² g` on the axis is the second derivative of `t ↦ g(t, 0)`. -/
theorem deriv_deriv_axis (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ W) :
    deriv (deriv fun t => g (t, 0)) t = axialTimeDeriv (axialTimeDeriv g) (t, 0) := by
  have hT : IsOpen {t : ℝ | (t, (0 : ℝ)) ∈ W} :=
    hW.preimage (continuous_id.prodMk continuous_const)
  have hgt : ContDiffOn ℝ ∞ (axialTimeDeriv g) W := contDiffOn_axialTimeDeriv_of_isOpen hg hW
  have hev : (deriv fun t => g (t, 0)) =ᶠ[𝓝 t] fun t => axialTimeDeriv g (t, 0) := by
    filter_upwards [hT.mem_nhds ht] with t' ht'
    exact (axialTimeDeriv_eq_deriv
      ((hg.contDiffAt (hW.mem_nhds ht')).differentiableAt (by simp))).symm
  rw [hev.deriv_eq, axialTimeDeriv_eq_deriv
    ((hgt.contDiffAt (hW.mem_nhds ht)).differentiableAt (by simp))]

/-- **On the axis**: `(∂_sʲ a)″(t, 0) = −(4j + 2) ∂_s^{j+1} a(t, 0)`, for a pair solving the axial
Cauchy–Riemann system of weight `1`. -/
theorem deriv_deriv_axialRadialDeriv_iterate_axis (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W)
    (hb : ContDiffOn ℝ ∞ b W)
    (h₀ : ∀ q ∈ W, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ W, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) (j : ℕ) {t : ℝ}
    (ht : (t, (0 : ℝ)) ∈ W) :
    deriv (deriv fun t => axialRadialDeriv^[j] a (t, 0)) t =
      -(4 * j + 2) * axialRadialDeriv^[j + 1] a (t, 0) := by
  rw [deriv_deriv_axis hW (contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hW j) ht,
    axialTimeDeriv_two_axialRadialDeriv_iterate hW ha hb h₀ h₁ j ht]
  ring

end Axis

/-! ## Holomorphic data -/

section Holomorphic

variable {f : ℂ → ℂ} {D : Set ℂ}

theorem holA_axis (f : ℂ → ℂ) (t : ℝ) : holA f (t, 0) = (f t).re := by
  simp [holA, holW]

theorem mem_holDomain_axis {t : ℝ} : (t, (0 : ℝ)) ∈ holDomain D ↔ (t : ℂ) ∈ D := by
  simp [holDomain, holW]

/-- The constant of `Δᵐ` on the axis: `(−1)ʲ/∏_{i<j}(4i + 2)`. -/
def fueterAxisConst (j : ℕ) : ℝ := (-1) ^ j / ∏ i ∈ Finset.range j, (4 * (i : ℝ) + 2)

/-- `d/dt Re g(t) = Re g′(t)` for `g` holomorphic near the real point `t`. -/
theorem hasDerivAt_re_comp {g : ℂ → ℂ} {t : ℝ} (hg : DifferentiableAt ℂ g t) :
    HasDerivAt (fun t : ℝ => (g t).re) (deriv g t).re t :=
  hg.hasDerivAt.real_of_complex

/-- **The radial derivatives on the axis**: `∂_sʲ a(t, 0) = (−1)ʲ Re f⁽²ʲ⁾(t)/∏_{i<j}(4i + 2)` for
the coefficient `a` of the slice function of an intrinsic holomorphic `f`. -/
theorem axialRadialDeriv_iterate_holA_axis (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) (j : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ D) :
    axialRadialDeriv^[j] (holA f) (t, 0) = fueterAxisConst j * (iteratedDeriv (2 * j) f t).re := by
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  have h₀ := fun q hq => (holA_holB_cauchyRiemann hD hf hint (q := q) hq).1
  have h₁ := fun q hq => (holA_holB_cauchyRiemann hD hf hint (q := q) hq).2
  have hT : IsOpen {t : ℝ | (t : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  have han : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD
  have hdk : ∀ k, ∀ t : ℝ, (t : ℂ) ∈ D → DifferentiableAt ℂ (iteratedDeriv k f) t :=
    fun k t ht => by
      rw [iteratedDeriv_eq_iterate]; exact ((han.iterated_deriv k) _ ht).differentiableAt
  -- the second derivative of `c Re f⁽ᵏ⁾(t)`
  have hψ : ∀ (c : ℝ) (k : ℕ) (t : ℝ), (t : ℂ) ∈ D →
      deriv (deriv fun t : ℝ => c * (iteratedDeriv k f t).re) t =
        c * (iteratedDeriv (k + 2) f t).re := by
    intro c k t ht
    have hev : (deriv fun t : ℝ => c * (iteratedDeriv k f t).re) =ᶠ[𝓝 t]
        fun t : ℝ => c * (iteratedDeriv (k + 1) f t).re := by
      filter_upwards [hT.mem_nhds ht] with t' ht'
      rw [((hasDerivAt_re_comp (hdk k t' ht')).const_mul c).deriv, iteratedDeriv_succ]
    rw [hev.deriv_eq, ((hasDerivAt_re_comp (hdk (k + 1) t ht)).const_mul c).deriv,
      ← iteratedDeriv_succ]
  induction j generalizing t with
  | zero =>
    simp [fueterAxisConst, holA_axis]
  | succ j ih =>
    have hev : (fun t => axialRadialDeriv^[j] (holA f) (t, 0)) =ᶠ[𝓝 t]
        fun t : ℝ => fueterAxisConst j * (iteratedDeriv (2 * j) f t).re := by
      filter_upwards [hT.mem_nhds ht] with t' ht'
      exact ih ht'
    have h := deriv_deriv_axialRadialDeriv_iterate_axis hU ha hb h₀ h₁ j
      (mem_holDomain_axis.2 ht)
    rw [(hev.deriv).deriv_eq, hψ _ _ t ht] at h
    have hpos : (0 : ℝ) < 4 * j + 2 := by positivity
    have hP : ∏ i ∈ Finset.range (j + 1), (4 * (i : ℝ) + 2) =
        (∏ i ∈ Finset.range j, (4 * (i : ℝ) + 2)) * (4 * j + 2) := Finset.prod_range_succ _ _
    have hP0 : ∏ i ∈ Finset.range j, (4 * (i : ℝ) + 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by positivity
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, fueterAxisConst, hP]
    field_simp
    rw [fueterAxisConst] at h
    field_simp at h
    linear_combination h

end Holomorphic

/-! ## The theorem -/

/-- `γ_m = 4ᵐ m! (−1)ᵐ/∏_{i<m}(4i + 2)`. -/
def fueterSceConst (m : ℕ) : ℝ := 4 ^ m * m.factorial * fueterAxisConst m

/-- `∏_{i<m}(4i + 2) m! = (2m)!`. -/
theorem prod_four_mul_add_two_mul_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, (4 * (i : ℝ) + 2)) * m.factorial = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
      push_cast [Nat.factorial_succ]; ring
    have e2 : ((2 * (m + 1)).factorial : ℝ) = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      push_cast [Nat.factorial_succ]
      ring
    rw [Finset.prod_range_succ, e1, e2, ← ih]
    ring

/-- **`γ_m = (−4)ᵐ (m!)²/(2m)!`**, the source's `(−1)^{(n−1)/2} (n − 1)!!/(n − 2)!!`. -/
theorem fueterSceConst_eq (m : ℕ) :
    fueterSceConst m = (-4) ^ m * (m.factorial : ℝ) ^ 2 / (2 * m).factorial := by
  have h := prod_four_mul_add_two_mul_factorial m
  have hP : ∏ i ∈ Finset.range m, (4 * (i : ℝ) + 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by positivity
  have hF : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  rw [fueterSceConst, fueterAxisConst, ← h,
    show (-4 : ℝ) ^ m = (-1) ^ m * 4 ^ m by rw [← mul_pow]; norm_num]
  field_simp

/-- **`γ_m` through double factorials** [DDG23, Theorem 4.2, pp. 9–10]: for `n = 2m + 1`,
`γ_m = (−1)^{(n−1)/2} (n − 1)!!/(n − 2)!!`, here `(−1)ᵐ (2m)!!/(2m − 1)!!`. -/
theorem fueterSceConst_eq_doubleFactorial (m : ℕ) :
    fueterSceConst m = (-1) ^ m * ((Nat.doubleFactorial (2 * m) : ℕ) : ℝ) /
      ((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) := by
  rw [fueterSceConst_eq]
  rcases m with _ | m
  · simp
  have h1 := Nat.doubleFactorial_two_mul (m + 1)
  have h2 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h2
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, h2, h1]
  have h3 : ((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have h4 : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  rw [show (-4 : ℝ) ^ (m + 1) = (-1) ^ (m + 1) * 2 ^ (m + 1) * 2 ^ (m + 1) by
    rw [← mul_pow, ← mul_pow]; norm_num]
  ring

/-- **`γ_m` through the Γ-function** [DDG23, Remark 4.8, p. 13]: for `n = 2m + 1`,
`γ_m = (−1)^{(1−n)/2} 2^{n−1}/(n − 1)! Γ((n + 1)/2)²`, the constant of Theorem 4.7 in all
dimensions, here `(−1)ᵐ 2^{2m}/(2m)! Γ(m + 1)²`. -/
theorem fueterSceConst_eq_Gamma (m : ℕ) :
    fueterSceConst m = (-1) ^ m * 2 ^ (2 * m) / ((2 * m).factorial : ℝ) *
      Real.Gamma ((((2 * m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 := by
  rw [fueterSceConst_eq, show (((2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, pow_mul, show (-4 : ℝ) ^ m = (-1) ^ m * (2 ^ 2) ^ m by
      rw [← mul_pow]; norm_num]
  ring

/-- **The Fueter–Sce map is a multiple of the generalized CK extension of `f⁽ⁿ⁻¹⁾`**
[DDG23, Theorem 4.2, pp. 9–10]: for `n = 2m + 1`, `f` holomorphic on an open `D ⊆ ℂ` with
`f(z̄) = f(z)‾` and `t₀ ∈ D` real, `Δ_{n+1}ᵐ [f(x₀ + x)] = γ_m GCK[f⁽²ᵐ⁾]` near `(t₀, 0)`,
`γ_m = (−4)ᵐ (m!)²/(2m)!` (`fueterSceConst_eq`). -/
theorem eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic (m : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (generalizedCKAnalytic fun t => (fueterSceConst m * (iteratedDeriv (2 * m) f t).re) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
      (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  set N := 2 * m + 1
  have hU := isOpen_holDomain hD
  obtain ⟨ha, hb⟩ := contDiffOn_holA_holB hD hf
  have h₀ := fun q hq => (holA_holB_cauchyRiemann hD hf hint (q := q) hq).1
  have h₁ := fun q hq => (holA_holB_cauchyRiemann hD hf hint (q := q) hq).2
  set G := smoothCKLaplacian^[m] (smoothAxial N (holA f) (holB f))
  set A' : ℝ × ℝ → ℝ := fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holA f) q
  set B' : ℝ × ℝ → ℝ := fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holB f) q
  have hEq : EqOn G (smoothAxial N A' B') (axialDomain N (holDomain D)) :=
    smoothCKLaplacian_iterate_smoothAxial_eqOn_odd m hU ha hb h₀ h₁
  -- the Clifford-valued form, one coefficient pair at `S = ∅`
  set aS : Finset (Fin N) → ℝ × ℝ → ℝ := fun S => if S = ∅ then A' else fun _ => 0
  set bS : Finset (Fin N) → ℝ × ℝ → ℝ := fun S => if S = ∅ then B' else fun _ => 0
  set G' := fun p => ∑ S, smoothAxial N (aS S) (bS S) p * euclideanCliffordBasis N S
  have hsum : ∀ p, smoothAxial N A' B' p = G' p := by
    intro p
    simp only [G']
    rw [Finset.sum_eq_single ∅]
    · simp [aS, bS, euclideanCliffordBasis_empty]
    · intro S _ hS
      simp [aS, bS, hS, smoothAxial]
    · simp
  have hGm := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m hD hf hint
  have hDo : IsOpen (axialDomain N (holDomain D)) := isOpen_axialDomain hU
  have hG'm : SmoothCKMonogenicOnNhd G' (axialDomain N (holDomain D)) := fun p hp =>
    (hGm p hp).congr_of_eventuallyEq (by
      filter_upwards [hDo.mem_nhds hp] with q hq
      exact (hEq hq).trans (hsum q))
  have hA' : ContDiffOn ℝ ∞ A' (holDomain D) :=
    contDiffOn_const.mul (contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU m)
  have hB' : ContDiffOn ℝ ∞ B' (holDomain D) :=
    contDiffOn_const.mul (contDiffOn_axialRadialDeriv_iterate_of_isOpen hb hU m)
  have haS : ∀ S, ContDiffOn ℝ ∞ (aS S) (holDomain D) := fun S => by
    by_cases h : S = ∅
    · simpa [aS, h] using hA'
    · simpa [aS, h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ)) _)
  have hbS : ∀ S, ContDiffOn ℝ ∞ (bS S) (holDomain D) := fun S => by
    by_cases h : S = ∅
    · simpa [bS, h] using hB'
    · simpa [bS, h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ)) _)
  have ht0U : (t₀, (0 : ℝ)) ∈ holDomain D := mem_holDomain_axis.2 ht₀
  obtain ⟨-, ε, hε, hE⟩ := eqOn_generalizedCKAnalytic_of_axial (by omega) hU haS hbS hG'm ht0U
  -- the values on the axis
  have haxis : ∀ t : ℝ, (t : ℂ) ∈ D → euclideanCliffordCoordinateEquiv N (G' (t, 0)) =
      (fueterSceConst m * (iteratedDeriv (2 * m) f t).re) •
        euclideanCliffordCoordinateEquiv N 1 := by
    intro t ht
    rw [← hsum]
    simp only [smoothAxial, A', B', euclideanSqNorm, euclideanNormSq, Pi.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, map_zero,
      smul_zero, add_zero]
    rw [axialRadialDeriv_iterate_holA_axis hD hf hint m ht, map_smul, fueterSceConst]
    congr 1
    ring
  -- conclude on a small ball
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU _ ht0U
  refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
  have hpε : p ∈ axialDomain N (Metric.ball (t₀, 0) ε) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpU : p ∈ axialDomain N (holDomain D) :=
    hball (Metric.ball_subset_ball (min_le_right _ _) hp)
  have hT : IsOpen {t : ℝ | (t : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  have hp1 : (p.1 : ℂ) ∈ D := by
    refine mem_holDomain_axis.1 (hball ?_)
    have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < min ε δ := hp
    rw [Prod.dist_eq] at hq
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact ((le_max_left _ _).trans_lt hq).trans_le (min_le_right _ _)
  have hfg : (fun t => euclideanCliffordCoordinateEquiv N (G' (t, 0))) =ᶠ[𝓝 p.1]
      fun t => (fueterSceConst m * (iteratedDeriv (2 * m) f t).re) •
        euclideanCliffordCoordinateEquiv N 1 := by
    filter_upwards [hT.mem_nhds hp1] with t ht
    exact haxis t ht
  rw [show G p = G' p by rw [hEq hpU, hsum]]
  exact (hE hpε).trans (generalizedCKAnalytic_congr hfg)

/-- **The plane wave decomposition of the Fueter–Sce map** [DDG23, Theorem 5.3, p. 16], odd
`n = 2m + 1`: near a real point `t₀` of `D`, with `g = γ_m f⁽²ᵐ⁾` on the real axis given by its
power series `∑ₖ (t − t₀)ᵏ cₖ` and `g(q) = ∑ₖ (q − t₀)ᵏ cₖ` its slice extension,
`σ(S^{n−1}) Δᵐ [f(x₀ + x)] = ∫_{S^{n−1}} g(x₀ + ⟨x, ω⟩ ω) dσ(ω)`, in coordinates. -/
theorem integral_planeWave_eq_smoothCKLaplacian_iterate_holomorphic (m : ℕ) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ R > 0, ∃ c : ℕ → EuclideanCliffordAlgebra (2 * m + 1),
      (∀ t, |t - t₀| < R → (fueterSceConst m * (iteratedDeriv (2 * m) f t).re) •
        euclideanCliffordCoordinateEquiv (2 * m + 1) 1 =
          ∑' k, (t - t₀) ^ k • euclideanCliffordCoordinateEquiv (2 * m + 1) (c k)) ∧
      ∃ ε > 0, ∀ p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε),
        ∫ η, euclideanCliffordCoordinateEquiv (2 * m + 1)
            (sliceSeries t₀ c (planeWavePoint p η)) ∂sphereMeasure (2 * m + 1) =
          (sphereMeasure (2 * m + 1)).real Set.univ • euclideanCliffordCoordinateEquiv (2 * m + 1)
            ((smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f))) p) := by
  set N := 2 * m + 1
  set g : ℝ → EuclideanCliffordCoordinates N := fun t =>
    (fueterSceConst m * (iteratedDeriv (2 * m) f t).re) • euclideanCliffordCoordinateEquiv N 1
  -- `g` is analytic at `t₀`
  have han : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD
  have hgan : AnalyticAt ℝ g t₀ := by
    have h1 : AnalyticAt ℂ (iteratedDeriv (2 * m) f) (t₀ : ℂ) := by
      rw [iteratedDeriv_eq_iterate]; exact (han.iterated_deriv (2 * m)) _ ht₀
    have h2 : AnalyticAt ℝ (fun t : ℝ => (iteratedDeriv (2 * m) f t).re) t₀ := by
      have h3 : AnalyticAt ℝ (fun t : ℝ => iteratedDeriv (2 * m) f (t : ℂ)) t₀ :=
        h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt t₀)
      exact Complex.reCLM.analyticAt _ |>.comp h3
    exact (analyticAt_const.mul h2).smul analyticAt_const
  obtain ⟨R, hR, c, hc, hfc⟩ := exists_powSeries_of_analyticAt hgan
  refine ⟨R, hR, c, hfc, ?_⟩
  obtain ⟨ε, hε, hE⟩ := eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m hD hf
      hint ht₀
  refine ⟨min ε (generalizedCKRadius R), lt_min hε (generalizedCKRadius_pos hR), fun p hp => ?_⟩
  have hpε : p ∈ axialDomain N (Metric.ball (t₀, 0) ε) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpR := abs_add_euclideanNorm_lt_of_mem hR (min_le_right _ _) hp
  rw [integral_sliceSeries_planeWave (by omega) t₀ hc hpR, hE hpε,
    generalizedCKSeries_eq_generalizedCKAnalytic (by omega) hc hfc hpR]

/-! ## The first equality, through `(1/r)∂_r` -/

/-- `Re f(t + ir) = a(t, r²)` for an intrinsic `f`, where `t + i|r| ∈ D`. -/
theorem holRe_eq_holA_sq {f : ℂ → ℂ} {D : Set ℂ} (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t r : ℝ}
    (h : (t : ℂ) + |r| * I ∈ D) : holRe f (t, r) = holA f (t, r ^ 2) := by
  have hW : holW (r ^ 2) = |r| * I := by
    simp [holW, sq_nonneg r, Real.sqrt_sq_eq_abs]
  have hc : (t : ℂ) - |r| * I = conj ((t : ℂ) + |r| * I) := by
    simp [map_add, map_mul, Complex.conj_ofReal]
    ring
  have hre : (f ((t : ℂ) + r * I)).re = (f ((t : ℂ) + |r| * I)).re := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · have : (t : ℂ) + r * I = conj ((t : ℂ) + |r| * I) := by
        rw [abs_of_neg hr]; simp [map_add, map_mul, Complex.conj_ofReal]
      rw [this, hint _ h, Complex.conj_re]
  simp only [holRe, holA, hW]
  rw [hre, hc, hint _ h, Complex.div_ofNat_re, Complex.add_re, Complex.conj_re]
  ring

/-- **The operator `(1/r)∂_r` on functions of `r²`**: on `0 < |r| < δ`, where `(t, r²)` stays in
`holDomain D` and `t + i|r|` in `D`, `((1/r)∂_r)ʲ [Re f(t + i·)](r) = 2ʲ ∂_sʲ a(t, r²)`. -/
theorem iterate_inv_mul_deriv_holRe {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t δ : ℝ}
    (hδ : ∀ r : ℝ, |r| < δ → (t, r ^ 2) ∈ holDomain D ∧ (t : ℂ) + |r| * I ∈ D) (j : ℕ) {r : ℝ}
    (hr0 : r ≠ 0) (hr : |r| < δ) :
    ((fun g : ℝ → ℝ => fun s => s⁻¹ * deriv g s)^[j] (fun s => holRe f (t, s))) r =
      2 ^ j * axialRadialDeriv^[j] (holA f) (t, r ^ 2) := by
  have hU := isOpen_holDomain hD
  have ha := (contDiffOn_holA_holB hD hf).1
  have hO : IsOpen {s : ℝ | s ≠ 0 ∧ |s| < δ} :=
    isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)
  induction j generalizing r with
  | zero => simpa using holRe_eq_holA_sq hint (hδ r hr).2
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hev : ((fun g : ℝ → ℝ => fun s => s⁻¹ * deriv g s)^[j] (fun s => holRe f (t, s))) =ᶠ[𝓝 r]
        fun s => 2 ^ j * axialRadialDeriv^[j] (holA f) (t, s ^ 2) := by
      filter_upwards [hO.mem_nhds ⟨hr0, hr⟩] with s hs
      exact ih hs.1 hs.2
    have hA : DifferentiableAt ℝ (axialRadialDeriv^[j] (holA f)) (t, r ^ 2) :=
      ((contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU j).contDiffAt
        (hU.mem_nhds (hδ r hr).1)).differentiableAt (by simp)
    have hpath : HasDerivAt (fun s : ℝ => ((t, s ^ 2) : ℝ × ℝ)) ((0 : ℝ), 2 * r) r := by
      have h := (hasDerivAt_const r t).prodMk (hasDerivAt_pow 2 r)
      simpa using h
    have hd : HasDerivAt (fun s => 2 ^ j * axialRadialDeriv^[j] (holA f) (t, s ^ 2))
        (2 ^ j * fderiv ℝ (axialRadialDeriv^[j] (holA f)) (t, r ^ 2) ((0 : ℝ), 2 * r)) r :=
      (hA.hasFDerivAt.comp_hasDerivAt r hpath).const_mul (2 ^ j : ℝ)
    rw [hev.deriv_eq, hd.deriv, Function.iterate_succ_apply' axialRadialDeriv]
    have hv : ((0 : ℝ), 2 * r) = (2 * r) • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hv, map_smul, smul_eq_mul, axialRadialDeriv]
    field_simp
    ring

/-- **The Fueter–Sce map through `(1/r)∂_r`** [DDG23, Theorem 4.2, p. 9, the first equality],
`n = 2m + 1`:
`Δᵐ [f(x₀ + x)] = (2m)!! GCK[L]`, `L(x₀) = lim_{r→0} ((1/r)∂_r)ᵐ α(x₀, r)` for `α(x₀, r) = Re f(x₀ + ir)`,
near every real point of `D`; the limit is `2ᵐ ∂_sᵐ a(x₀, 0)`, `a(x₀, r²) = α(x₀, r)`. -/
theorem exists_tendsto_iterate_inv_mul_deriv_holRe_eqOn (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ ε > 0, ∃ L : ℝ → ℝ,
      (∀ t, |t - t₀| < ε → Tendsto (fun r =>
        ((fun g : ℝ → ℝ => fun s => s⁻¹ * deriv g s)^[m] (fun s => holRe f (t, s))) r)
          (𝓝[≠] 0) (𝓝 (L t))) ∧
      EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
        (generalizedCKAnalytic fun t =>
          (((2 * m)‼ : ℝ) * L t) • euclideanCliffordCoordinateEquiv (2 * m + 1) 1)
        (axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε)) := by
  have hU := isOpen_holDomain hD
  have ha := (contDiffOn_holA_holB hD hf).1
  obtain ⟨ε₁, hε₁, hE⟩ :=
    eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic m hD hf hint ht₀
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hD _ ht₀
  set L : ℝ → ℝ := fun t => 2 ^ m * (fueterAxisConst m * (iteratedDeriv (2 * m) f t).re)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, L, fun t ht => ?_, fun p hp => ?_⟩
  · have htD : (t : ℂ) ∈ D := hball (by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact ht.trans_le (min_le_right _ _))
    have ht0 : (t, (0 : ℝ)) ∈ holDomain D := mem_holDomain_axis.2 htD
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 hU _ ht0
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 hD _ htD
    set δ := min 1 (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min one_pos (lt_min hδ₁ hδ₂)
    have hδr : ∀ r : ℝ, |r| < δ → (t, r ^ 2) ∈ holDomain D ∧ (t : ℂ) + |r| * I ∈ D := by
      intro r hr
      have hr1 : |r| < 1 := hr.trans_le (min_le_left _ _)
      have hr2 : |r| < δ₁ := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hr3 : |r| < δ₂ := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨hb₁ ?_, hb₂ ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
          max_eq_right (abs_nonneg _), abs_of_nonneg (sq_nonneg r)]
        calc r ^ 2 = |r| * |r| := by rw [abs_mul_abs_self, sq]
          _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hr1.le (abs_nonneg _)
          _ < δ₁ := by linarith
      · rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_I,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_abs]
        exact hr3
    have hc : ContinuousAt (fun r : ℝ => 2 ^ m * axialRadialDeriv^[m] (holA f) (t, r ^ 2)) 0 := by
      have hA := ((contDiffOn_axialRadialDeriv_iterate_of_isOpen ha hU m).contDiffAt
        (hU.mem_nhds (by simpa using ht0))).continuousAt
      have h0 : ((t, (0 : ℝ) ^ 2) : ℝ × ℝ) = (t, 0) := by simp
      exact continuousAt_const.mul
        ((h0 ▸ hA).comp (f := fun r : ℝ => ((t, r ^ 2) : ℝ × ℝ)) (by fun_prop))
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hlim
    rw [axialRadialDeriv_iterate_holA_axis hD hf hint m htD] at hlim
    refine hlim.congr' ?_
    have hO : {s : ℝ | |s| < δ} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hδ)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO] with r hr0 hr
    exact (iterate_inv_mul_deriv_holRe hD hf hint hδr m hr0 hr).symm
  · have hp1 : p ∈ axialDomain (2 * m + 1) (Metric.ball (t₀, 0) ε₁) :=
      Metric.ball_subset_ball (min_le_left _ _) hp
    rw [hE hp1]
    congr 1
    funext t
    congr 1
    simp only [L, fueterSceConst, Nat.doubleFactorial_two_mul]
    push_cast
    rw [show (4 : ℝ) ^ m = 2 ^ m * 2 ^ m by rw [← mul_pow]; norm_num]
    ring

end CliffordAnalysis
