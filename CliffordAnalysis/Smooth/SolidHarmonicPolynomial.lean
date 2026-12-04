/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.ScalarHarmonic
public import ClassicalAnalysis.PolynomialFischer.HeckeFourier
public import ClassicalAnalysis.Fourier.SolidHarmonicFourier

/-!
# Solid harmonics are harmonic polynomials; Poisson-type limits by subordination

A solid harmonic `Q` of degree `p` on `ℝ^d` (`IsSolidHarmonic` of
`ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`: smooth, homogeneous, harmonic) is the evaluation of
a homogeneous scalar harmonic polynomial, so the Hecke identity of `ClassicalAnalysis/PolynomialFischer/HeckeFourier.lean`
applies to it; with Gaussian subordination this gives the distributional limits behind the
boundary values of the generalized Cauchy kernels of [BDKD05bb, Proposition 5.3]
(`Hardy/GeneralizedCauchyBoundary.lean`):

* `eq_iteratedFDeriv_of_homogeneous` (`ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`) — a smooth
  homogeneous function of degree `p` is its `p`-th Taylor term `(1/p!) DᵖQ(0)(x, …, x)`;
* `solidTaylorPoly`, `exists_mvPolynomial_of_isSolidHarmonic` — **a solid harmonic is a harmonic
  polynomial**: its Taylor polynomial is homogeneous, `ScalarHarmonic` and evaluates to `Q`;
* `integral_gaussian_solidHarmonic_smul_fourier` — the Hecke identity as a pairing,
  `∫ e^{−πt|x|²} Q 𝓕φ = (−i)ᵖ t^{−d/2−p} ∫ e^{−π|ξ|²/t} Q φ`;
* `integral_rpow_add_solidHarmonic_smul_fourier` — subordination of `(x₀² + |x|²)^{−β} Q(x)`,
  `x₀ ≠ 0`, by Fubini; `integrable_rpow_add_solidHarmonic_smul`,
  `integrable_norm_inv_solidHarmonic_smul` — the integrability it needs;
* `tendsto_integral_mul_rpow_add_solidHarmonic_smul_fourier` (and `_neg`) — **(A)**,
  `β = (d + 1)/2 + p`: `∫ x₀(x₀² + |x|²)^{−β} Q 𝓕φ → ±(−i)ᵖ π^β/Γ(β) ∫ Qφ` as `x₀ → 0±`, through
  `t = u/x₀²` and dominated convergence on `(0, ∞) × ℝ^d`;
* `tendsto_integral_rpow_add_solidHarmonic_smul_fourier` — **(B)**, `p ≥ 1`,
  `β = (d − 1)/2 + p`: `∫ (x₀² + |x|²)^{−β} Q 𝓕φ → (−i)ᵖ π^β/Γ(β) ∫ |ξ|^{−1} Q φ` as `x₀ → 0`,
  by dominated convergence and `∫₀^∞ t^{−3/2} e^{−π|ξ|²/t} dt = |ξ|^{−1}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped FourierTransform InnerProductSpace SchwartzMap Laplacian ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {d : ℕ}

/-- The polynomial `(1/p!) ∑_{r} DᵖQ(0)(e_{r₁}, …, e_{r_p}) X_{r₁} ⋯ X_{r_p}` of the `p`-th Taylor
term of `Q` at `0`. -/
def solidTaylorPoly (p : ℕ) (Q : EuclideanSpace ℝ (Fin d) → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (p.factorial : ℝ)⁻¹ * ∑ r : Fin p → Fin d,
    MvPolynomial.C (iteratedFDeriv ℝ p Q 0 (fun j => EuclideanSpace.single (r j) 1)) *
      ∏ j, MvPolynomial.X (r j)

theorem solidTaylorPoly_isHomogeneous (p : ℕ) (Q : EuclideanSpace ℝ (Fin d) → ℝ) :
    (solidTaylorPoly p Q).IsHomogeneous p := by
  have hr : ∀ r : Fin p → Fin d, (∏ j, MvPolynomial.X (R := ℝ) (r j)).IsHomogeneous p := fun r => by
    have hX := MvPolynomial.IsHomogeneous.prod (R := ℝ) Finset.univ
      (fun j => MvPolynomial.X (σ := Fin d) (r j)) (fun _ => 1)
      (fun j _ => MvPolynomial.isHomogeneous_X ℝ (r j))
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hX
  exact (MvPolynomial.IsHomogeneous.sum Finset.univ _ p fun r _ => (hr r).C_mul _).C_mul _

theorem polyEval_solidTaylorPoly (p : ℕ) (Q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    polyEval (solidTaylorPoly p Q) x =
      (p.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ p Q 0 (fun _ => x) := by
  classical
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  have hM : iteratedFDeriv ℝ p Q 0 (fun _ => x) = ∑ r : Fin p → Fin d,
      (∏ j, x (r j)) * iteratedFDeriv ℝ p Q 0 (fun j => EuclideanSpace.single (r j) 1) := by
    conv_lhs => rw [hx]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [hM]
  simp only [polyEval, solidTaylorPoly, map_mul, MvPolynomial.eval_C, map_sum, map_prod,
    MvPolynomial.eval_X]
  congr 1
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **A solid harmonic is a harmonic polynomial**: for `Q` smooth, homogeneous of degree `p` and
harmonic on `ℝ^d`, its Taylor polynomial is homogeneous of degree `p`, scalar harmonic, and
evaluates to `Q`. -/
theorem exists_mvPolynomial_of_isSolidHarmonic {p : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : IsSolidHarmonic p Q) :
    ∃ q : MvPolynomial (Fin d) ℝ, q.IsHomogeneous p ∧ ScalarHarmonic q ∧
      ∀ x, polyEval q x = Q x := by
  have heval : ∀ x, polyEval (solidTaylorPoly p Q) x = Q x := fun x => by
    rw [polyEval_solidTaylorPoly, ← eq_iteratedFDeriv_of_homogeneous hQ.contDiff hQ.homogeneous]
  refine ⟨solidTaylorPoly p Q, solidTaylorPoly_isHomogeneous p Q, ?_, heval⟩
  rw [scalarHarmonic_iff_laplacian_scalarRealizeL2_eq_zero]
  have : scalarRealizeL2 d (solidTaylorPoly p Q) = Q := funext fun y => (heval y).trans rfl
  rw [this, hQ.harmonic]

/-! ## The Gaussian pairing and subordination -/

section Pairing

variable (hd : 0 < d)
include hd

/-- **The Hecke identity for a solid harmonic**, as a pairing: for `t > 0`,
`∫ e^{−πt|x|²} Q(x) 𝓕φ(x) dx = (−i)^q t^{−d/2−q} ∫ e^{−π|ξ|²/t} Q(ξ) φ(ξ) dξ`. -/
theorem integral_gaussian_solidHarmonic_smul_fourier {q : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : IsSolidHarmonic q Q) {t : ℝ} (ht : 0 < t) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, (rexp (-(π * ‖x‖ ^ 2) * t) * Q x) • 𝓕 (⇑φ) x =
      ((-Complex.I) ^ q * ((t ^ (-((d : ℝ) / 2 + q)) : ℝ) : ℂ)) •
        ∫ ξ, (rexp (-(π * ‖ξ‖ ^ 2) / t) * Q ξ) • φ ξ := by
  obtain ⟨P, hh, hP, he⟩ := exists_mvPolynomial_of_isSolidHarmonic hQ
  have hQ' : Q = polyEval P := funext fun x => (he x).symm
  subst hQ'
  rw [integral_gaussian_polyEval_smul_fourier hd hh hP ht φ]
  congr 4
  rw [← pow_add, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
    ← Real.rpow_neg ht.le]
  congr 1; push_cast; ring

/-- **Gaussian subordination of `(x₀² + |x|²)^{−β} Q(x)`**: for `x₀ ≠ 0`, `β > 0`,
`∫ (x₀² + |x|²)^{−β} Q(x) 𝓕φ(x) dx = (−i)^q π^β/Γ(β) ∫₀^∞ t^{β−1−d/2−q} e^{−πx₀²t}
∫ e^{−π|ξ|²/t} Q(ξ) φ(ξ) dξ dt`. -/
theorem integral_rpow_add_solidHarmonic_smul_fourier {q : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : IsSolidHarmonic q Q) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    {β : ℝ} (hβ : 0 < β) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) * Q x) • 𝓕 (⇑φ) x =
      ((-Complex.I) ^ q * ((π ^ β / Real.Gamma β : ℝ) : ℂ)) • ∫ t in Ioi (0 : ℝ),
        (t ^ (β - 1 - ((d : ℝ) / 2 + q)) * rexp (-(π * x₀ ^ 2) * t)) •
          ∫ ξ, (rexp (-(π * ‖ξ‖ ^ 2) / t) * Q ξ) • φ ξ := by
  set Fs : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 φ with hFs'
  set F : EuclideanSpace ℝ (Fin d) → ℂ := 𝓕 (⇑φ) with hF
  have hFs : F = ⇑Fs := by rw [hF, hFs', SchwartzMap.fourier_coe]
  have hFc : Continuous F := by rw [hFs]; exact Fs.continuous
  have hx0 : 0 < x₀ ^ 2 := by positivity
  set ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => x₀ ^ 2 + ‖x‖ ^ 2 with hρ
  have hρpos : ∀ x, 0 < ρ x := fun x => by simp only [hρ]; positivity
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  set C₁ : ℝ := π ^ β / Real.Gamma β with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hQc : Continuous Q := hQ.contDiff.continuous
  obtain ⟨CQ, hCQ0, hCQ⟩ := hQ.exists_abs_le
  set f₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun z =>
    (C₁ * (z.2 ^ (β - 1) * rexp (-(π * ρ z.1) * z.2)) * Q z.1) • F z.1 with hf₁
  have hK₁ : ∀ x, IntegrableOn (fun t : ℝ => t ^ (β - 1) * rexp (-(π * ρ x) * t)) (Ioi 0) :=
    fun x => by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := β - 1)
        (b := π * ρ x) (by linarith) one_pos (by have := hρpos x; positivity)
      simpa only [Real.rpow_one, mul_comm (π * ρ x)] using h
  have hsub : ∀ x, ρ x ^ (-β) =
      C₁ * ∫ t in Ioi (0 : ℝ), t ^ (β - 1) * rexp (-(π * ρ x) * t) := fun x => by
    have h := rpow_neg_eq_integral_gaussian (a := 2 * β) (r := Real.sqrt (ρ x)) (by linarith)
      (Real.sqrt_pos.2 (hρpos x))
    rw [Real.sq_sqrt (hρpos x).le, show 2 * β / 2 = β by ring, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hρpos x).le, show 1 / 2 * -(2 * β) = -β by ring] at h
    exact h
  have hρm : Continuous ρ := by simp only [hρ]; fun_prop
  have hf₁m : Measurable f₁ := by
    have h1 : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
        C₁ * (z.2 ^ (β - 1) * rexp (-(π * ρ z.1) * z.2)) * Q z.1 := by
      refine (measurable_const.mul ((measurable_snd.pow_const _).mul ?_)).mul
        (hQc.measurable.comp measurable_fst)
      exact Real.continuous_exp.measurable.comp ((by fun_prop :
        Continuous fun z : EuclideanSpace ℝ (Fin d) × ℝ => -(π * ρ z.1) * z.2).measurable)
    exact h1.smul (hFc.measurable.comp measurable_fst)
  have hnorm₁ : ∀ x, ∫ t in Ioi (0 : ℝ), ‖f₁ (x, t)‖ = ρ x ^ (-β) * (|Q x| * ‖F x‖) := by
    intro x
    rw [hsub x]
    have : ∀ t ∈ Ioi (0 : ℝ), ‖f₁ (x, t)‖ =
        (C₁ * (t ^ (β - 1) * rexp (-(π * ρ x) * t))) * (|Q x| * ‖F x‖) :=
      fun t (ht : 0 < t) => by
        rw [hf₁, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        ring
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, integral_const_mul]
  have hint₁ : Integrable f₁ (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hf₁m.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x =>
      ((hK₁ x).const_mul C₁ |>.mul_const (Q x)).smul_const (F x), ?_⟩
    have hb : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        (x₀ ^ 2) ^ (-β) * CQ * (‖x‖ ^ q * ‖Fs x‖)) :=
      (Fs.integrable_pow_mul volume q).const_mul _
    refine hb.mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (((hρm.rpow_const fun x => Or.inl (hρpos x).ne').mul
        (continuous_abs.comp hQc)).mul hFc.norm).aestronglyMeasurable.congr
        (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply, Function.comp_apply]; rw [mul_assoc]; exact (hnorm₁ x).symm)
    · rw [hnorm₁ x, Real.norm_of_nonneg (by have := hρpos x; positivity), ← hFs]
      have h1 : ρ x ^ (-β) ≤ (x₀ ^ 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos hx0 (by simp only [hρ]; nlinarith [norm_nonneg x])
          (by linarith)
      have h2 := hCQ x
      calc ρ x ^ (-β) * (|Q x| * ‖F x‖) ≤ (x₀ ^ 2) ^ (-β) * ((CQ * ‖x‖ ^ q) * ‖F x‖) := by
            gcongr
        _ = _ := by ring
  have hA : ∫ x, (ρ x ^ (-β) * Q x) • F x = ∫ x, ∫ t in Ioi (0 : ℝ), f₁ (x, t) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf₁]
    rw [integral_smul_const, integral_mul_const, integral_const_mul, ← hsub x]
  have hC : ∀ t ∈ Ioi (0 : ℝ), ∫ x, f₁ (x, t) = ((-Complex.I) ^ q * (C₁ : ℂ)) •
      ((t ^ (β - 1 - ((d : ℝ) / 2 + q)) * rexp (-(π * x₀ ^ 2) * t)) •
        ∫ ξ, (rexp (-(π * ‖ξ‖ ^ 2) / t) * Q ξ) • φ ξ) := fun t (ht : 0 < t) => by
    have e : ∀ x, f₁ (x, t) = (C₁ * t ^ (β - 1) * rexp (-(π * x₀ ^ 2) * t)) •
        ((rexp (-(π * ‖x‖ ^ 2) * t) * Q x) • F x) := by
      intro x
      simp only [hf₁, smul_smul, hρ]
      congr 1
      rw [show -(π * (x₀ ^ 2 + ‖x‖ ^ 2)) * t = -(π * x₀ ^ 2) * t + -(π * ‖x‖ ^ 2) * t by ring,
        Real.exp_add]
      ring
    simp_rw [e]
    rw [integral_smul, integral_gaussian_solidHarmonic_smul_fourier hd hQ ht φ,
      show t ^ (β - 1 - ((d : ℝ) / 2 + q)) = t ^ (β - 1) * t ^ (-((d : ℝ) / 2 + q)) by
        rw [← Real.rpow_add ht]; ring_nf]
    simp only [Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  show ∫ x, (ρ x ^ (-β) * Q x) • F x = _
  rw [hA, integral_integral_swap hint₁, setIntegral_congr_fun measurableSet_Ioi hC,
    integral_smul]

omit hd in
/-- `(x₀² + |x|²)^{−β} Q(x) φ(x)` is integrable for `x₀ ≠ 0`, `β ≥ 0`, `φ` Schwartz. -/
theorem integrable_rpow_add_solidHarmonic_smul {q : ℕ} {Q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ : IsSolidHarmonic q Q) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun x => ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) * Q x) • φ x) := by
  obtain ⟨CQ, hCQ0, hCQ⟩ := hQ.exists_abs_le
  have hQc : Continuous Q := hQ.contDiff.continuous
  have hx0 : 0 < x₀ ^ 2 := by positivity
  refine ((φ.integrable_pow_mul volume q).const_mul ((x₀ ^ 2) ^ (-β) * CQ)).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact ((((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
      x₀ ^ 2 + ‖x‖ ^ 2).rpow_const
      fun x => Or.inl (by positivity)).mul hQc).smul φ.continuous).aestronglyMeasurable
  · have hρ : 0 < x₀ ^ 2 + ‖x‖ ^ 2 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρ _)]
    have h1 : (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) ≤ (x₀ ^ 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by nlinarith [norm_nonneg x]) (by linarith)
    calc (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) * |Q x| * ‖φ x‖
        ≤ (x₀ ^ 2) ^ (-β) * (CQ * ‖x‖ ^ q) * ‖φ x‖ := by gcongr; exact hCQ x
      _ = _ := by ring

omit hd in
/-- `|ξ|^{−1} Q(ξ) φ(ξ)` is integrable for `Q` of degree `q ≥ 1` and `φ` Schwartz. -/
theorem integrable_norm_inv_solidHarmonic_smul {q : ℕ} (hq : 1 ≤ q)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : IsSolidHarmonic q Q)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ => ‖ξ‖ ^ (-1 : ℝ) * (|Q ξ| * ‖φ ξ‖)) := by
  obtain ⟨CQ, hCQ0, hCQ⟩ := hQ.exists_abs_le
  have hQc : Continuous Q := hQ.contDiff.continuous
  refine ((φ.integrable_pow_mul volume (q - 1)).const_mul CQ).mono' ?_
    (Eventually.of_forall fun ξ => ?_)
  · exact ((measurable_norm.pow_const _).mul ((continuous_abs.comp hQc).measurable.mul
      φ.continuous.norm.measurable)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · have h0 := hCQ 0
      rw [norm_zero, zero_pow (by omega), mul_zero, abs_nonpos_iff] at h0
      simp [h0]; positivity
    · have hn := norm_pos_iff.2 hξ
      have hpow : ‖ξ‖ ^ q = ‖ξ‖ * ‖ξ‖ ^ (q - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [Real.rpow_neg_one]
      calc ‖ξ‖⁻¹ * (|Q ξ| * ‖φ ξ‖) ≤ ‖ξ‖⁻¹ * ((CQ * ‖ξ‖ ^ q) * ‖φ ξ‖) := by
            gcongr; exact hCQ ξ
        _ = CQ * (‖ξ‖ ^ (q - 1) * ‖φ ξ‖) := by rw [hpow]; field_simp

/-- **The conjugate Poisson-type limit** (B): for `Q` solid harmonic of degree `q ≥ 1` and
`β = (d − 1)/2 + q`, as `x₀ → 0`, `x₀ ≠ 0`,
`∫ (x₀² + |x|²)^{−β} Q(x) 𝓕φ(x) dx → (−i)^q π^β/Γ(β) ∫ |ξ|^{−1} Q(ξ) φ(ξ) dξ`. -/
theorem tendsto_integral_rpow_add_solidHarmonic_smul_fourier {q : ℕ} (hq : 1 ≤ q)
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : IsSolidHarmonic q Q)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2 + q)) * Q x) •
        𝓕 (⇑φ) x) (𝓝[≠] 0)
      (𝓝 (((-Complex.I) ^ q * ((π ^ (((d : ℝ) - 1) / 2 + q) /
        Real.Gamma (((d : ℝ) - 1) / 2 + q) : ℝ) : ℂ)) •
          ∫ ξ, (‖ξ‖ ^ (-1 : ℝ) * Q ξ) • φ ξ)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set β : ℝ := ((d : ℝ) - 1) / 2 + q with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ≠ 0 := by
    rw [ae_iff]; simp
  have hQc : Continuous Q := hQ.contDiff.continuous
  set c : ℂ := (-Complex.I) ^ q * ((π ^ β / Real.Gamma β : ℝ) : ℂ) with hc
  set μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  set H : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun x₀ z =>
    (z.1 ^ (-(1 / 2 : ℝ) - 1) * rexp (-(π * x₀ ^ 2) * z.1) *
      (rexp (-(π * ‖z.2‖ ^ 2) / z.1) * Q z.2)) • φ z.2 with hH
  have hexp : β - 1 - ((d : ℝ) / 2 + q) = -(1 / 2 : ℝ) - 1 := by rw [hβdef]; ring
  have hHm : ∀ x₀, AEStronglyMeasurable (H x₀) μ := fun x₀ => by
    have h1 : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        z.1 ^ (-(1 / 2 : ℝ) - 1) * rexp (-(π * x₀ ^ 2) * z.1) *
          (rexp (-(π * ‖z.2‖ ^ 2) / z.1) * Q z.2) := by
      refine ((measurable_fst.pow_const _).mul ?_).mul (Measurable.mul ?_
        (hQc.measurable.comp measurable_snd))
      · exact Real.continuous_exp.measurable.comp ((by fun_prop : Continuous fun z :
          ℝ × EuclideanSpace ℝ (Fin d) => -(π * x₀ ^ 2) * z.1).measurable)
      · refine Real.continuous_exp.measurable.comp (Measurable.div ?_ measurable_fst)
        exact (by fun_prop : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          -(π * ‖z.2‖ ^ 2)).measurable
    exact (h1.smul (φ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  have hpos : ∀ᵐ z ∂μ, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  -- the bound `H 0` is integrable
  have hval : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ) - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t) =
        ‖ξ‖ ^ (-1 : ℝ) := fun ξ hξ => by
    have hn := norm_pos_iff.2 hξ
    rw [integral_rpow_mul_exp_neg_div (by norm_num) (by positivity),
      Real.mul_rpow pi_pos.le (by positivity), ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hn.le,
      neg_neg, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, mul_comm, ← mul_assoc,
      ← Real.rpow_add pi_pos]
    norm_num
  have hH0 : Integrable (H 0) μ := by
    rw [integrable_prod_iff' (hHm 0)]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with ξ hξ
      have hβ' : 0 < π * ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
      have hI := integrableOn_rpow_mul_exp_neg_div (c := -(1 / 2 : ℝ)) (β := π * ‖ξ‖ ^ 2)
        (by norm_num) hβ'
      refine (show IntegrableOn (fun t : ℝ => (t ^ (-(1 / 2 : ℝ) - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t) *
          Q ξ) • φ ξ) (Ioi (0 : ℝ)) volume from
        (hI.mul_const (Q ξ)).smul_const (φ ξ)).congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [hH, mul_assoc]
    · refine (integrable_norm_inv_solidHarmonic_smul hq hQ φ).congr ?_
      filter_upwards [hae] with ξ hξ
      have : ∀ t ∈ Ioi (0 : ℝ), ‖H 0 (t, ξ)‖ =
          (t ^ (-(1 / 2 : ℝ) - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) * (|Q ξ| * ‖φ ξ‖) :=
        fun t (ht : 0 < t) => by
          simp only [hH, norm_smul, Real.norm_eq_abs, abs_mul]
          rw [abs_of_pos (by positivity : (0 : ℝ) < t ^ (-(1 / 2 : ℝ) - 1)),
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          simp; ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, hval ξ hξ]
  have hbound : ∀ x₀, ∀ᵐ z ∂μ, ‖H x₀ z‖ ≤ ‖H 0 z‖ := fun x₀ => by
    filter_upwards [hpos] with z hz
    have he : rexp (-(π * x₀ ^ 2) * z.1) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        nlinarith [pi_pos, sq_nonneg x₀, mul_nonneg pi_pos.le (sq_nonneg x₀)])
    simp only [hH, norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
      zero_mul, Real.exp_zero, mul_one]
    have h0 : 0 ≤ |z.1 ^ (-(1 / 2 : ℝ) - 1)| * (rexp (-(π * ‖z.2‖ ^ 2) / z.1) * |Q z.2|) :=
      by positivity
    nlinarith [norm_nonneg (φ z.2), abs_nonneg (z.1 ^ (-(1 / 2 : ℝ) - 1)),
      mul_nonneg h0 (norm_nonneg (φ z.2)), Real.exp_pos (-(π * ‖z.2‖ ^ 2) / z.1),
      abs_nonneg (Q z.2)]
  have hHi : ∀ x₀, Integrable (H x₀) μ := fun x₀ => hH0.norm.mono' (hHm x₀) (by
    filter_upwards [hbound x₀] with z hz using hz)
  -- the pairing as an integral over the product
  have hEq : ∀ x₀ : ℝ, x₀ ≠ 0 → ∫ x, ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) * Q x) • 𝓕 (⇑φ) x =
      c • ∫ z, H x₀ z ∂μ := fun x₀ hx₀ => by
    rw [integral_rpow_add_solidHarmonic_smul_fourier hd hQ hx₀ hβ φ, integral_prod _ (hHi x₀), hexp]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← integral_smul]
    congr 1; funext ξ
    simp only [hH, smul_smul]
  have hlim : Tendsto (fun x₀ => ∫ z, H x₀ z ∂μ) (𝓝[≠] 0) (𝓝 (∫ z, H 0 z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖H 0 z‖)
      (Eventually.of_forall hHm) (Eventually.of_forall hbound) hH0.norm
      (Eventually.of_forall fun z => ?_)
    refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
    simp only [hH]
    fun_prop
  have hval0 : ∫ z, H 0 z ∂μ = ∫ ξ, (‖ξ‖ ^ (-1 : ℝ) * Q ξ) • φ ξ := by
    rw [integral_prod_symm _ hH0]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    have e : ∀ t, H 0 (t, ξ) = ((t ^ (-(1 / 2 : ℝ) - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) * Q ξ) • φ ξ :=
      fun t => by simp [hH, mul_assoc]
    simp_rw [e]
    rw [integral_smul_const, integral_mul_const, hval ξ hξ]
  rw [← hval0]
  refine (hlim.const_smul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ hx₀
  exact (hEq x₀ hx₀).symm

/-- **The Poisson-type limit** (A): for `Q` solid harmonic of degree `q` and
`β = (d + 1)/2 + q`, as `x₀ → 0+`,
`∫ x₀ (x₀² + |x|²)^{−β} Q(x) 𝓕φ(x) dx → (−i)^q π^β/Γ(β) ∫ Q(ξ) φ(ξ) dξ`. -/
theorem tendsto_integral_mul_rpow_add_solidHarmonic_smul_fourier {q : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : IsSolidHarmonic q Q)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (x₀ * ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2 + q)) * Q x)) •
        𝓕 (⇑φ) x) (𝓝[>] 0)
      (𝓝 (((-Complex.I) ^ q * ((π ^ (((d : ℝ) + 1) / 2 + q) /
        Real.Gamma (((d : ℝ) + 1) / 2 + q) : ℝ) : ℂ)) • ∫ ξ, Q ξ • φ ξ)) := by
  set β : ℝ := ((d : ℝ) + 1) / 2 + q with hβdef
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hQc : Continuous Q := hQ.contDiff.continuous
  obtain ⟨CQ, hCQ0, hCQ⟩ := hQ.exists_abs_le
  set c : ℂ := (-Complex.I) ^ q * ((π ^ β / Real.Gamma β : ℝ) : ℂ) with hc
  set μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  set f : ℝ → ℝ := fun u => u ^ (-(1 / 2 : ℝ)) * rexp (-π * u) with hf
  set H : ℝ → ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun x₀ z =>
    (f z.1 * (rexp (-(π * x₀ ^ 2 * ‖z.2‖ ^ 2) / z.1) * Q z.2)) • φ z.2 with hH
  have hexp : β - 1 - ((d : ℝ) / 2 + q) = -(1 / 2 : ℝ) := by rw [hβdef]; ring
  have hfi : IntegrableOn f (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := π)
      (by norm_num) one_pos pi_pos
    simpa only [Real.rpow_one, hf] using h
  have hgi : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => Q ξ • φ ξ) := by
    refine ((φ.integrable_pow_mul volume q).const_mul CQ).mono'
      (hQc.measurable.smul φ.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCQ ξ) (norm_nonneg _)
  have hH0e : H 0 = fun z => f z.1 • (Q z.2 • φ z.2) := by
    funext z; simp [hH, mul_assoc]
  have hH0 : Integrable (H 0) μ := by rw [hH0e]; exact hfi.smul_prod hgi
  have hHm : ∀ x₀, AEStronglyMeasurable (H x₀) μ := fun x₀ => by
    have h1 : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        f z.1 * (rexp (-(π * x₀ ^ 2 * ‖z.2‖ ^ 2) / z.1) * Q z.2) := by
      refine (Measurable.mul ?_ (Measurable.mul ?_ (hQc.measurable.comp measurable_snd)))
      · exact ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).comp measurable_fst
      · refine Real.continuous_exp.measurable.comp (Measurable.div ?_ measurable_fst)
        exact (by fun_prop : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          -(π * x₀ ^ 2 * ‖z.2‖ ^ 2)).measurable
    exact (h1.smul (φ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
  have hpos : ∀ᵐ z ∂μ, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hbound : ∀ x₀, ∀ᵐ z ∂μ, ‖H x₀ z‖ ≤ ‖H 0 z‖ := fun x₀ => by
    filter_upwards [hpos] with z hz
    have he : rexp (-(π * x₀ ^ 2 * ‖z.2‖ ^ 2) / z.1) ≤ 1 := Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (by have := pi_pos; simp only [neg_nonpos]; positivity)
        hz.le)
    simp only [hH, norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      neg_zero, zero_div, Real.exp_zero, one_mul]
    have h0 : 0 ≤ |f z.1| * |Q z.2| * ‖φ z.2‖ := by positivity
    nlinarith [abs_nonneg (f z.1), abs_nonneg (Q z.2), norm_nonneg (φ z.2),
      mul_nonneg (mul_nonneg (abs_nonneg (f z.1)) (abs_nonneg (Q z.2))) (norm_nonneg (φ z.2)),
      Real.exp_pos (-(π * x₀ ^ 2 * ‖z.2‖ ^ 2) / z.1)]
  have hHi : ∀ x₀, Integrable (H x₀) μ := fun x₀ => hH0.norm.mono' (hHm x₀) (by
    filter_upwards [hbound x₀] with z hz using hz)
  have hEq : ∀ x₀ : ℝ, 0 < x₀ →
      ∫ x, (x₀ * ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) * Q x)) • 𝓕 (⇑φ) x = c • ∫ z, H x₀ z ∂μ := by
    intro x₀ hx₀
    have hx2 : 0 < x₀ ^ 2 := by positivity
    have e : ∀ x, (x₀ * ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) * Q x)) • 𝓕 (⇑φ) x =
        x₀ • (((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-β) * Q x) • 𝓕 (⇑φ) x) := fun x => mul_smul _ _ _
    simp_rw [e]
    rw [integral_smul, integral_rpow_add_solidHarmonic_smul_fourier hd hQ hx₀.ne' hβ φ, hexp,
      smul_comm, integral_prod _ (hHi x₀)]
    congr 1
    set g : ℝ → ℂ := fun t => (t ^ (-(1 / 2 : ℝ)) * rexp (-(π * x₀ ^ 2) * t)) •
      ∫ ξ, (rexp (-(π * ‖ξ‖ ^ 2) / t) * Q ξ) • φ ξ with hg
    have hsub := integral_comp_mul_left_Ioi g 0 (inv_pos.2 hx2)
    rw [mul_zero, inv_inv] at hsub
    have hval : ∫ t in Ioi (0 : ℝ), g t = (x₀ ^ 2)⁻¹ • ∫ u in Ioi (0 : ℝ), g ((x₀ ^ 2)⁻¹ * u) := by
      rw [hsub, smul_smul, inv_mul_cancel₀ hx2.ne', one_smul]
    rw [hval, smul_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    simp only [hg, smul_smul]
    rw [← integral_smul]
    congr 1; funext ξ
    simp only [hH, hf, smul_smul]
    congr 1
    have h1 : ((x₀ ^ 2)⁻¹ * u) ^ (-(1 / 2 : ℝ)) = x₀ * u ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hu.le, Real.inv_rpow hx2.le, ← Real.rpow_neg hx2.le,
        neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hx₀.le]
      norm_num
    have h2 : -(π * ‖ξ‖ ^ 2) / ((x₀ ^ 2)⁻¹ * u) = -(π * x₀ ^ 2 * ‖ξ‖ ^ 2) / u := by
      field_simp
    have h3 : -(π * x₀ ^ 2) * ((x₀ ^ 2)⁻¹ * u) = -π * u := by field_simp
    rw [h1, h2, h3]
    field_simp
  have hlim : Tendsto (fun x₀ => ∫ z, H x₀ z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, H 0 z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖H 0 z‖)
      (Eventually.of_forall hHm) (Eventually.of_forall hbound) hH0.norm
      (Eventually.of_forall fun z => ?_)
    refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
    simp only [hH]
    fun_prop
  have hf1 : ∫ u in Ioi (0 : ℝ), f u = 1 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2 : ℝ)) (b := π) one_pos
      (by norm_num) pi_pos
    simp only [Real.rpow_one, div_one, hf] at h ⊢
    rw [h, show -(-(1 / 2 : ℝ) + 1) = -(1 / 2) by ring, show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, Real.rpow_neg pi_pos.le]
    have : (0 : ℝ) < π ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos pi_pos _
    field_simp
  have hval0 : ∫ z, H 0 z ∂μ = ∫ ξ, Q ξ • φ ξ := by
    rw [hH0e]
    exact (integral_prod_smul (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume) f
      (fun ξ => Q ξ • φ ξ)).trans (by rw [hf1, one_smul])
  rw [← hval0]
  refine (hlim.const_smul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  exact (hEq x₀ hx₀).symm

/-- (A) from the left: as `x₀ → 0−` the limit is `−(−i)^q π^β/Γ(β) ∫ Qφ`, the kernel being odd in
`x₀`. -/
theorem tendsto_integral_mul_rpow_add_solidHarmonic_smul_fourier_neg {q : ℕ}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hQ : IsSolidHarmonic q Q)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (x₀ * ((x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2 + q)) * Q x)) •
        𝓕 (⇑φ) x) (𝓝[<] 0)
      (𝓝 (-(((-Complex.I) ^ q * ((π ^ (((d : ℝ) + 1) / 2 + q) /
        Real.Gamma (((d : ℝ) + 1) / 2 + q) : ℝ) : ℂ)) • ∫ ξ, Q ξ • φ ξ))) := by
  have h0 : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝 0) := by
    have := (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    simpa using this
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0) using neg_pos.2 hx
  have h := ((tendsto_integral_mul_rpow_add_solidHarmonic_smul_fourier hd hQ φ).comp hneg).neg
  refine h.congr fun x₀ => ?_
  simp only [Function.comp_apply, neg_sq, neg_mul, neg_smul, integral_neg, neg_neg]

end Pairing

end CliffordAnalysis
