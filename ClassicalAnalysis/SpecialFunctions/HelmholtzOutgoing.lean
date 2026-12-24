/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The outgoing radial solution of the Helmholtz equation

Clifford-free. For real `μ > −1` and `k ≠ 0`, the Laplace integral

  `g(r) = ∫₀^∞ e^{−r(t − ik)} (t² − 2ikt)^μ dt`   (`helmOutgoing`, `r > 0`)

is, up to a constant factor, `r^{−ν} H^{(1)}_ν(kr)` with `ν = μ + ½`, `H^{(1)}_ν` the Hankel
function of the first kind, written through its Poisson-type integral (with `s = t − ik` the
weight is `(s² + k²)^μ`). It solves the radial Helmholtz equation in dimension `2μ + 3`,
`g'' + ((2μ + 2)/r) g' + k² g = 0` (`hasDerivAt_helmOutgoing`, `hasDerivAt_helmOutgoingDeriv`):
the derivative `g' = −∫₀^∞ (t − ik) e^{−r(t − ik)} (t² − 2ikt)^μ dt` (`helmOutgoingDeriv`) is
taken under the integral sign, and the equation is
`∫₀^∞ (d/dt)[e^{−r(t − ik)} (t² − 2ikt)^{μ+1}] dt = 0`. Its behaviour:

* **at the origin** (`tendsto_rpow_mul_helmOutgoingDeriv`, `tendsto_rpow_mul_helmOutgoing`):
  `r^{2μ+2} g'(r) → −Γ(2μ + 2)` and `r^{2μ+2} g(r) → 0`, the normalization of a fundamental
  solution after division by `Γ(2μ + 2)` and the area of the unit sphere (substitution `t = τ/r`
  and dominated convergence);
* **at infinity** (`exists_norm_helmOutgoing_sub_le`, `exists_norm_helmOutgoingDeriv_sub_le`):
  `g(r) = (−2ik)^μ Γ(μ + 1) r^{−(μ+1)} e^{ikr} + O(r^{−(μ+2)})` (`helmOutgoingAmp`), and the
  Sommerfeld radiation condition `g'(r) − ik g(r) = O(r^{−(μ+2)})`: `g` is outgoing (the same
  substitution and the mean value theorem in `1/r`);
* for `μ = 0` (dimension `3`) `g(r) = e^{ikr}/r` (`helmOutgoing_zero`).

In `ℝ^{N+1}` (`μ = (N − 2)/2`) the normalized solution `g/Γ(N)` (`helmRadialOut`,
`helmRadialOutDeriv`) has the specification of the singular solution of
`ClassicalAnalysis/ODE/RadialODE.lean` (`helmRadialOut_spec`); its real part is a real singular
solution with that normalization (`helmRadialOut_re_spec`), its imaginary part a real solution with
`r^N` times it and its derivative tending to `0` (`helmRadialOut_im_spec`); it decays like
`r^{−N/2}` with its derivative, and satisfies the radiation condition (`helmRadialOut_decay`,
`exists_norm_helmRadialOutDeriv_le`). It is the radial profile of the outgoing fundamental
solution of `Δ + k²` that [ABBDeSS12b, §4] writes through `H^{(1)}_0`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Real
open Complex (I)

namespace ClassicalAnalysis

/-! ## The weight -/

/-- The base `aτ² − 2ibτ` of the weight; `t² − 2ikt` is `outgoingBase 1 k t`. -/
def outgoingBase (a b τ : ℝ) : ℂ := (a * τ ^ 2 : ℝ) - (2 * b * τ : ℝ) * I

private theorem outgoingBase_re (a b τ : ℝ) : (outgoingBase a b τ).re = a * τ ^ 2 := by
  simp only [outgoingBase, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]
  ring

private theorem outgoingBase_im (a b τ : ℝ) : (outgoingBase a b τ).im = -(2 * b * τ) := by
  simp only [outgoingBase, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re]
  ring

private theorem outgoingBase_mem_slitPlane {a b τ : ℝ} (hb : b ≠ 0) (hτ : 0 < τ) :
    outgoingBase a b τ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, outgoingBase_im]
  right
  have : 2 * b * τ ≠ 0 := by positivity
  exact neg_ne_zero.2 this

private theorem outgoingBase_eq_mul (a b τ : ℝ) :
    outgoingBase a b τ = (τ : ℂ) * ((a * τ : ℝ) - (2 * b : ℝ) * I) := by
  simp only [outgoingBase]; push_cast; ring

private theorem norm_sub_I_mul_ge {x y : ℝ} : |y| ≤ ‖((x : ℂ) - (y : ℂ) * I)‖ := by
  have := Complex.abs_im_le_norm ((x : ℂ) - (y : ℂ) * I)
  simpa using this

private theorem norm_sub_I_mul_ge_re {x y : ℝ} : |x| ≤ ‖((x : ℂ) - (y : ℂ) * I)‖ := by
  have := Complex.abs_re_le_norm ((x : ℂ) - (y : ℂ) * I)
  simpa using this

private theorem norm_sub_I_mul_le {x y : ℝ} : ‖((x : ℂ) - (y : ℂ) * I)‖ ≤ |x| + |y| := by
  refine (norm_sub_le _ _).trans ?_
  simp

/-- `‖aτ² − 2ibτ‖ = τ ‖aτ − 2ib‖` for `τ ≥ 0`. -/
private theorem norm_outgoingBase {a b τ : ℝ} (hτ : 0 ≤ τ) :
    ‖outgoingBase a b τ‖ = τ * ‖((a * τ : ℝ) : ℂ) - ((2 * b : ℝ) : ℂ) * I‖ := by
  rw [outgoingBase_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]

/-- For `0 < c ≤ x ≤ y` and `q ≤ m`: `x^q ≤ c^q + 1 + y^m`. -/
private theorem rpow_le_of_mem_Icc {c x y q : ℝ} {m : ℕ} (hc : 0 < c) (hcx : c ≤ x) (hxy : x ≤ y)
    (hqm : q ≤ m) : x ^ q ≤ c ^ q + 1 + y ^ m := by
  have hx : 0 < x := hc.trans_le hcx
  have h1 : 0 ≤ c ^ q := (rpow_pos_of_pos hc _).le
  have h2 : 0 ≤ y ^ m := pow_nonneg (hx.le.trans hxy) _
  rcases le_or_gt 1 x with h | h
  · have : x ^ q ≤ x ^ (m : ℝ) := rpow_le_rpow_of_exponent_le h hqm
    rw [rpow_natCast] at this
    have : x ^ m ≤ y ^ m := pow_le_pow_left₀ hx.le hxy m
    linarith
  · rcases le_or_gt 0 q with hq | hq
    · have : x ^ q ≤ 1 := rpow_le_one hx.le h.le hq
      linarith
    · have : x ^ q ≤ c ^ q := rpow_le_rpow_of_nonpos hc hcx hq.le
      linarith

/-- `t ↦ t^a e^{−bt}` is integrable on `(0, ∞)` for `a > −1`, `b > 0`. -/
private theorem integrableOn_rpow_mul_exp_neg {a b : ℝ} (ha : -1 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ a * rexp (-(b * t))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow ha one_pos hb).congr_fun (fun t ht => ?_)
    measurableSet_Ioi
  simp [rpow_one]

/-- For `c > 0` and any `q` there are `A, B ≥ 0` and `m` with `x^q ≤ A + Bτ^m` whenever
`c ≤ x ≤ τ + c`, `τ ≥ 0`. -/
private theorem exists_rpow_le_add (q : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ A B : ℝ, ∃ m : ℕ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ τ x : ℝ, 0 ≤ τ → c ≤ x → x ≤ τ + c →
      x ^ q ≤ A + B * τ ^ m := by
  set m := ⌈q⌉₊
  refine ⟨c ^ q + 1 + 2 ^ (m - 1) * c ^ m, 2 ^ (m - 1), m, by positivity, by positivity,
    fun τ x hτ hlo hhi => ?_⟩
  have h1 := rpow_le_of_mem_Icc hc hlo hhi (Nat.le_ceil q)
  have h2 := add_pow_le hτ hc.le m
  nlinarith

/-- **The bound of the weight**: for `k ≠ 0` there are `A, B ≥ 0` and `m` with
`‖(aτ² − 2ikτ)^q‖ ≤ τ^q (A + Bτ^m)` for `0 ≤ a ≤ 1`, `τ > 0`. -/
private theorem exists_norm_outgoingBase_cpow_le (q : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ∃ A B : ℝ, ∃ m : ℕ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ, 0 < τ →
      ‖outgoingBase a k τ ^ (q : ℂ)‖ ≤ τ ^ q * (A + B * τ ^ m) := by
  have hk2 : 0 < 2 * |k| := by positivity
  obtain ⟨A, B, m, hA, hB, h⟩ := exists_rpow_le_add q hk2
  refine ⟨A, B, m, hA, hB, fun a ha τ hτ => ?_⟩
  rw [Complex.norm_cpow_real, norm_outgoingBase hτ.le, mul_rpow hτ.le (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left (h τ _ hτ.le ?_ ?_) (rpow_nonneg hτ.le _)
  · have := norm_sub_I_mul_ge (x := a * τ) (y := 2 * k)
    rwa [abs_mul, abs_two] at this
  · have := norm_sub_I_mul_le (x := a * τ) (y := 2 * k)
    rw [abs_mul (2 : ℝ) k, abs_two, abs_mul a τ, abs_of_nonneg ha.1, abs_of_pos hτ] at this
    nlinarith [ha.2]

/-- `t^q (A + Bt^m) e^{−bt}`, `q > −1`, is integrable on `(0, ∞)`. -/
private theorem integrableOn_bound {q b A B : ℝ} {m : ℕ} (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ q * (A + B * t ^ m) * rexp (-(b * t))) (Ioi 0) := by
  have h1 := (integrableOn_rpow_mul_exp_neg hq hb).const_mul A
  have h2 := (integrableOn_rpow_mul_exp_neg (a := q + m)
    (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) hb).const_mul B
  refine IntegrableOn.congr_fun (h1.add h2) (fun t ht => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  rw [rpow_add ht, rpow_natCast]
  ring

/-! ## The integrals -/

/-- `e^{−r(t − ik)}`. -/
def outgoingExp (r k t : ℝ) : ℂ := Complex.exp (-((r : ℂ) * ((t : ℂ) - (k : ℂ) * I)))

private theorem norm_outgoingExp (r k t : ℝ) : ‖outgoingExp r k t‖ = rexp (-(r * t)) := by
  rw [outgoingExp, Complex.norm_exp]
  congr 1
  simp

/-- **The outgoing radial solution** `g(r) = ∫₀^∞ e^{−r(t − ik)} (t² − 2ikt)^μ dt`. -/
def helmOutgoing (μ k r : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), outgoingExp r k t * outgoingBase 1 k t ^ (μ : ℂ)

/-- **Its derivative** `g'(r) = −∫₀^∞ (t − ik) e^{−r(t − ik)} (t² − 2ikt)^μ dt`. -/
def helmOutgoingDeriv (μ k r : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), -((t : ℂ) - (k : ℂ) * I) * outgoingExp r k t * outgoingBase 1 k t ^ (μ : ℂ)

/-- The moments `∫₀^∞ (t − ik)^i e^{−r(t − ik)} (t² − 2ikt)^μ dt`. -/
private def moment (μ k : ℝ) (i : ℕ) (r : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((t : ℂ) - (k : ℂ) * I) ^ i * outgoingExp r k t * outgoingBase 1 k t ^ (μ : ℂ)

private theorem continuousOn_outgoingBase_cpow (μ : ℝ) {k : ℝ} (hk : k ≠ 0) :
    ContinuousOn (fun t : ℝ => outgoingBase 1 k t ^ (μ : ℂ)) (Ioi 0) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.cpow ?_ continuousAt_const (outgoingBase_mem_slitPlane hk ht)
  unfold outgoingBase
  fun_prop

private theorem continuous_outgoingExp (r k : ℝ) : Continuous (outgoingExp r k) := by
  unfold outgoingExp; fun_prop

private theorem aestronglyMeasurable_integrand (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (i : ℕ) (r : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => ((t : ℂ) - (k : ℂ) * I) ^ i *
      outgoingExp r k t * outgoingBase 1 k t ^ (μ : ℂ)) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  exact (((by fun_prop : Continuous fun t : ℝ => ((t : ℂ) - (k : ℂ) * I) ^ i).mul
    (continuous_outgoingExp r k)).continuousOn).mul (continuousOn_outgoingBase_cpow μ hk)

private theorem integrableOn_moment (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) (i : ℕ) {r : ℝ}
    (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => ((t : ℂ) - (k : ℂ) * I) ^ i * outgoingExp r k t *
      outgoingBase 1 k t ^ (μ : ℂ)) (Ioi 0) := by
  obtain ⟨A, B, m, hA, hB, hw⟩ := exists_norm_outgoingBase_cpow_le μ hk
  have hmeas := aestronglyMeasurable_integrand μ hk i r
  have hint : IntegrableOn (fun t : ℝ => 2 ^ (i - 1) * (t ^ (μ + i) * (A + B * t ^ m) *
      rexp (-(r * t))) + 2 ^ (i - 1) * |k| ^ i * (t ^ μ * (A + B * t ^ m) * rexp (-(r * t))))
      (Ioi 0) :=
    ((integrableOn_bound (by have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith) hr).const_mul
      _).add
      ((integrableOn_bound hμ hr).const_mul _)
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_mul, norm_pow, norm_outgoingExp]
  have h1 : ‖(t : ℂ) - (k : ℂ) * I‖ ^ i ≤ 2 ^ (i - 1) * (t ^ i + |k| ^ i) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ i).trans (add_pow_le ht.le (abs_nonneg k) i)
    simpa [abs_of_pos ht] using norm_sub_I_mul_le (x := t) (y := k)
  have h2 := hw 1 ⟨zero_le_one, le_rfl⟩ t ht
  have h3 : t ^ (μ + i) = t ^ μ * t ^ i := by rw [rpow_add ht, rpow_natCast]
  rw [h3]
  have he : 0 < rexp (-(r * t)) := exp_pos _
  have hw0 : 0 ≤ t ^ μ * (A + B * t ^ m) := by positivity
  calc ‖(t : ℂ) - (k : ℂ) * I‖ ^ i * rexp (-(r * t)) * ‖outgoingBase 1 k t ^ (μ : ℂ)‖
      ≤ (2 ^ (i - 1) * (t ^ i + |k| ^ i)) * rexp (-(r * t)) * (t ^ μ * (A + B * t ^ m)) := by
        gcongr
    _ = _ := by ring

private theorem hasDerivAt_cexp_neg_mul (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (-(a * ((y : ℂ) - b))))
      (-a * Complex.exp (-(a * ((x : ℂ) - b)))) x := by
  have := ((((hasDerivAt_id' x).ofReal_comp).sub_const b).const_mul a).neg.cexp
  convert this using 1
  simp only [Pi.neg_apply, Complex.ofReal_one, mul_one]
  ring

private theorem hasDerivAt_outgoingExp (k t x : ℝ) :
    HasDerivAt (fun x : ℝ => outgoingExp x k t)
      (-((t : ℂ) - (k : ℂ) * I) * outgoingExp x k t) x := by
  have h := hasDerivAt_cexp_neg_mul ((t : ℂ) - (k : ℂ) * I) 0 x
  simp only [sub_zero] at h
  convert h using 2
  · rw [outgoingExp, mul_comm]
  · rw [outgoingExp, mul_comm (x : ℂ)]

/-- **The moments differentiated under the integral sign**:
`(d/dr) ∫ (t − ik)^i e^{−r(t − ik)} w = −∫ (t − ik)^{i+1} e^{−r(t − ik)} w`. -/
private theorem hasDerivAt_moment (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) (i : ℕ) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (moment μ k i) (-moment μ k (i + 1) r) r := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hs : Ioi (r / 2) ∈ 𝓝 r := Ioi_mem_nhds (half_lt_self hr)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (x t : ℝ) => ((t : ℂ) - (k : ℂ) * I) ^ i * outgoingExp x k t *
      outgoingBase 1 k t ^ (μ : ℂ))
    (F' := fun (x t : ℝ) => -(((t : ℂ) - (k : ℂ) * I) ^ (i + 1) * outgoingExp x k t *
      outgoingBase 1 k t ^ (μ : ℂ)))
    (bound := fun t : ℝ => ‖((t : ℂ) - (k : ℂ) * I) ^ (i + 1) * outgoingExp (r / 2) k t *
      outgoingBase 1 k t ^ (μ : ℂ)‖) hs
    (Filter.Eventually.of_forall fun x => aestronglyMeasurable_integrand μ hk i x)
    (integrableOn_moment μ hk hμ i hr) ?_ ?_
    (integrableOn_moment μ hk hμ (i + 1) hr2).norm ?_
  · have h2 := key.2
    rw [integral_neg] at h2
    exact h2
  · exact (aestronglyMeasurable_integrand μ hk (i + 1) r).neg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) x (hx : r / 2 < x)
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_outgoingExp, norm_outgoingExp]
    gcongr
  · filter_upwards with t x _
    have h := ((hasDerivAt_outgoingExp k t x).const_mul (((t : ℂ) - (k : ℂ) * I) ^ i)).mul_const
      (outgoingBase 1 k t ^ (μ : ℂ))
    convert h using 1
    ring

private theorem outgoingBase_one_eq (k t : ℝ) :
    outgoingBase 1 k t = (t : ℂ) ^ 2 - 2 * (k : ℂ) * I * t := by
  simp only [outgoingBase]; push_cast; ring

private theorem outgoingBase_one_eq_sq (k t : ℝ) :
    outgoingBase 1 k t = ((t : ℂ) - (k : ℂ) * I) ^ 2 + (k : ℂ) ^ 2 := by
  rw [outgoingBase_one_eq]; ring_nf; rw [Complex.I_sq]; ring

private theorem hasDerivAt_outgoingBase (k t : ℝ) :
    HasDerivAt (outgoingBase 1 k) (2 * ((t : ℂ) - (k : ℂ) * I)) t := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 - 2 * (k : ℂ) * I * z) (2 * (t : ℂ) - 2 * (k : ℂ) * I)
      (t : ℂ) := by
    have := (hasDerivAt_pow 2 (t : ℂ)).sub ((hasDerivAt_id (t : ℂ)).const_mul (2 * (k : ℂ) * I))
    convert this using 1
    · funext z; simp
    · norm_num
  have h2 := h.comp_ofReal
  have e : outgoingBase 1 k = fun t : ℝ => (t : ℂ) ^ 2 - 2 * (k : ℂ) * I * t :=
    funext (outgoingBase_one_eq k)
  rw [e]
  convert h2 using 1
  ring

private theorem hasDerivAt_outgoingExp_t (r k t : ℝ) :
    HasDerivAt (outgoingExp r k) (-(r : ℂ) * outgoingExp r k t) t :=
  hasDerivAt_cexp_neg_mul (r : ℂ) ((k : ℂ) * I) t

/-- **The moment identity** behind the radial equation:
`r(M₂ + k²M₀) = (2μ + 2)M₁`, from `∫₀^∞ (d/dt)[e^{−r(t − ik)}(t² − 2ikt)^{μ+1}] dt = 0`. -/
private theorem moment_identity (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (moment μ k 2 r + (k : ℂ) ^ 2 * moment μ k 0 r) =
      (2 * (μ : ℂ) + 2) * moment μ k 1 r := by
  set Φ := outgoingBase 1 k
  set F : ℝ → ℂ := fun t => outgoingExp r k t * Φ t ^ ((μ : ℂ) + 1)
  set J : ℕ → ℝ → ℂ := fun i t => ((t : ℂ) - (k : ℂ) * I) ^ i * outgoingExp r k t *
    outgoingBase 1 k t ^ (μ : ℂ)
  set f' : ℝ → ℂ := fun t => (2 * (μ : ℂ) + 2) * J 1 t - (r : ℂ) * J 2 t -
    (r : ℂ) * (k : ℂ) ^ 2 * J 0 t
  have hμ1 : ((μ : ℂ) + 1) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hF0 : F 0 = 0 := by
    simp only [F, Φ, outgoingBase_one_eq]
    simp [Complex.zero_cpow hμ1]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (f' t) t := by
    intro t (ht : 0 < t)
    have hΦ := hasDerivAt_outgoingBase k t
    have hslit := outgoingBase_mem_slitPlane (a := 1) hk ht
    have hpow := (Complex.hasStrictDerivAt_cpow_const (c := (μ : ℂ) + 1) hslit).hasDerivAt.comp
      t hΦ
    have h := (hasDerivAt_outgoingExp_t r k t).mul hpow
    have hne : outgoingBase 1 k t ≠ 0 := Complex.slitPlane_ne_zero hslit
    convert h using 1
    · rfl
    · simp only [f', J, Function.comp_def, add_sub_cancel_right]
      rw [Complex.cpow_add _ _ hne, Complex.cpow_one, outgoingBase_one_eq_sq]
      ring
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_outgoingExp r k).continuousAt.mul ?_
    have hc : ContinuousAt (fun t : ℝ => (Φ t, (μ : ℂ) + 1)) 0 := by
      simp only [Φ, outgoingBase_one_eq]
      fun_prop
    refine (Complex.continuousAt_cpow_zero_of_re_pos (z := (μ : ℂ) + 1) ?_).comp_of_eq hc ?_
    · simp; linarith
    · simp [Φ, outgoingBase_one_eq]
  have hint : IntegrableOn f' (Ioi 0) :=
    ((((integrableOn_moment μ hk hμ 1 hr).const_mul _).sub
      ((integrableOn_moment μ hk hμ 2 hr).const_mul _)).sub
      ((integrableOn_moment μ hk hμ 0 hr).const_mul _))
  have hlim : Tendsto F atTop (𝓝 0) := by
    obtain ⟨A, B, m, hA, hB, hw⟩ := exists_norm_outgoingBase_cpow_le (μ + 1) hk
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ + 1) r hr
    have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ + 1 + m) r hr
    have h3 := (h1.const_mul A).add (h2.const_mul B)
    rw [mul_zero, mul_zero, add_zero] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hw' := hw 1 ⟨zero_le_one, le_rfl⟩ t ht
    simp only [F]
    rw [norm_mul, norm_outgoingExp, rpow_add ht (μ + 1), rpow_natCast]
    push_cast at hw'
    calc rexp (-(r * t)) * ‖Φ t ^ ((μ : ℂ) + 1)‖
        ≤ rexp (-(r * t)) * (t ^ (μ + 1) * (A + B * t ^ m)) := by
          gcongr
      _ = _ := by rw [neg_mul]; ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  rw [hF0, sub_zero] at hFTC
  have e : ∫ t in Ioi (0 : ℝ), f' t = (2 * (μ : ℂ) + 2) * moment μ k 1 r -
      (r : ℂ) * moment μ k 2 r - (r : ℂ) * (k : ℂ) ^ 2 * moment μ k 0 r := by
    simp only [f', moment, J]
    rw [integral_sub, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul]
    · exact (integrableOn_moment μ hk hμ 1 hr).const_mul _
    · exact (integrableOn_moment μ hk hμ 2 hr).const_mul _
    · exact ((integrableOn_moment μ hk hμ 1 hr).const_mul _).sub
        ((integrableOn_moment μ hk hμ 2 hr).const_mul _)
    · exact (integrableOn_moment μ hk hμ 0 hr).const_mul _
  rw [e] at hFTC
  linear_combination -hFTC

private theorem helmOutgoing_eq_moment (μ k r : ℝ) : helmOutgoing μ k r = moment μ k 0 r := by
  simp [helmOutgoing, moment]

private theorem helmOutgoingDeriv_eq_moment (μ k r : ℝ) :
    helmOutgoingDeriv μ k r = -moment μ k 1 r := by
  simp only [helmOutgoingDeriv, moment, pow_one, neg_mul]
  exact integral_neg _

/-! ## The radial equation -/

/-- **`g' = helmOutgoingDeriv`**, by differentiation under the integral sign. -/
theorem hasDerivAt_helmOutgoing (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (helmOutgoing μ k) (helmOutgoingDeriv μ k r) r := by
  have e : helmOutgoing μ k = moment μ k 0 := funext (helmOutgoing_eq_moment μ k)
  rw [e, helmOutgoingDeriv_eq_moment]
  exact hasDerivAt_moment μ hk hμ 0 hr

/-- **The radial Helmholtz equation** `g'' + ((2μ + 2)/r) g' + k² g = 0` on `(0, ∞)`. -/
theorem hasDerivAt_helmOutgoingDeriv (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) {r : ℝ}
    (hr : 0 < r) :
    HasDerivAt (helmOutgoingDeriv μ k)
      (-((2 * (μ : ℂ) + 2) / r) * helmOutgoingDeriv μ k r -
        (k : ℂ) ^ 2 * helmOutgoing μ k r) r := by
  have e : helmOutgoingDeriv μ k = fun r => -moment μ k 1 r :=
    funext (helmOutgoingDeriv_eq_moment μ k)
  rw [e]
  have h := (hasDerivAt_moment μ hk hμ 1 hr).neg
  rw [neg_neg, show 1 + 1 = 2 from rfl] at h
  convert h using 1
  have hid := moment_identity μ hk hμ hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [helmOutgoing_eq_moment]
  field_simp
  linear_combination (-1 : ℂ) * hid

/-! ## The scaling `t = τ/r` -/

private theorem ofReal_mul_cpow {c : ℝ} (hc : 0 < c) (z w : ℂ) :
    ((c : ℂ) * z) ^ w = (c : ℂ) ^ w * z ^ w := by
  apply Complex.mul_cpow
  rw [Complex.arg_ofReal_of_nonneg hc.le, zero_add]
  exact Complex.arg_mem_Ioc z

private theorem outgoingBase_div_eq_zero {k r τ : ℝ} (hr : 0 < r) :
    outgoingBase 1 k (τ / r) = (((r ^ 2)⁻¹ : ℝ) : ℂ) * outgoingBase 1 (k * r) τ := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [outgoingBase]
  push_cast
  field_simp

private theorem outgoingBase_div_eq_infty {k r τ : ℝ} (hr : 0 < r) :
    outgoingBase 1 k (τ / r) = ((r⁻¹ : ℝ) : ℂ) * outgoingBase r⁻¹ k τ := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [outgoingBase]
  push_cast
  field_simp

private theorem outgoingExp_div {k r τ : ℝ} (hr : 0 < r) :
    outgoingExp r k (τ / r) = Complex.exp ((k * r : ℝ) * I) * (rexp (-τ) : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [outgoingExp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- `∫₀^∞ G(t) dt = r⁻¹ ∫₀^∞ G(τ/r) dτ`. -/
private theorem integral_Ioi_div (G : ℝ → ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), G t = (r⁻¹ : ℝ) • ∫ τ in Ioi (0 : ℝ), G (τ / r) := by
  have h := integral_comp_mul_left_Ioi G 0 (inv_pos.2 hr)
  rw [mul_zero] at h
  simp_rw [div_eq_inv_mul]
  rw [h, smul_smul, mul_inv_cancel₀ (inv_pos.2 hr).ne', one_smul]

private theorem cpow_inv_sq {r : ℝ} (hr : 0 < r) (μ : ℝ) :
    ((((r ^ 2)⁻¹ : ℝ) : ℂ)) ^ (μ : ℂ) = (((r ^ (2 * μ))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_cpow (by positivity), inv_rpow (by positivity), ← rpow_natCast,
    ← rpow_mul hr.le]
  norm_num

private theorem cpow_inv {r : ℝ} (hr : 0 < r) (μ : ℝ) :
    (((r⁻¹ : ℝ) : ℂ)) ^ (μ : ℂ) = (((r ^ μ)⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_cpow (by positivity), inv_rpow hr.le]

/-- The integral of the origin: `∫₀^∞ (τ − ikr) e^{−τ} (τ² − 2ikrτ)^μ dτ`. -/
private def originInt (μ k r : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), ((τ : ℂ) - ((k * r : ℝ) : ℂ) * I) * (rexp (-τ) : ℂ) *
    outgoingBase 1 (k * r) τ ^ (μ : ℂ)

/-- The integral of the origin for `g`: `∫₀^∞ e^{−τ} (τ² − 2ikrτ)^μ dτ`. -/
private def originInt0 (μ k r : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), (rexp (-τ) : ℂ) * outgoingBase 1 (k * r) τ ^ (μ : ℂ)

private theorem rpow_mul_helmOutgoingDeriv_eq (μ k : ℝ) {r : ℝ} (hr : 0 < r) :
    ((r ^ (2 * μ + 2) : ℝ) : ℂ) * helmOutgoingDeriv μ k r =
      -(Complex.exp ((k * r : ℝ) * I) * originInt μ k r) := by
  have hP : 0 < r ^ (2 * μ) := rpow_pos_of_pos hr _
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hP0 : ((r ^ (2 * μ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have e2 : r ^ (2 * μ + 2) = r ^ (2 * μ) * r ^ 2 := by
    rw [rpow_add hr, rpow_two]
  have e1 : r ^ (2 * μ + 1) = r ^ (2 * μ) * r := by
    rw [rpow_add hr, rpow_one]
  rw [helmOutgoingDeriv_eq_moment, moment, integral_Ioi_div _ hr]
  have hint : ∀ τ ∈ Ioi (0 : ℝ), ((((τ / r : ℝ) : ℂ) - (k : ℂ) * I) ^ 1 *
      outgoingExp r k (τ / r) * outgoingBase 1 k (τ / r) ^ (μ : ℂ)) =
      (((r ^ (2 * μ + 1))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) *
        (((τ : ℂ) - ((k * r : ℝ) : ℂ) * I) * (rexp (-τ) : ℂ) *
          outgoingBase 1 (k * r) τ ^ (μ : ℂ)) := by
    intro τ _
    rw [outgoingExp_div hr, outgoingBase_div_eq_zero hr,
      ofReal_mul_cpow (by positivity), cpow_inv_sq hr, e1]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_const_mul, ← originInt,
    Complex.real_smul, e2, e1]
  set Q := originInt μ k r
  set E := Complex.exp ((k * r : ℝ) * I)
  push_cast
  field_simp

private theorem rpow_mul_helmOutgoing_eq (μ k : ℝ) {r : ℝ} (hr : 0 < r) :
    ((r ^ (2 * μ + 2) : ℝ) : ℂ) * helmOutgoing μ k r =
      (r : ℂ) * (Complex.exp ((k * r : ℝ) * I) * originInt0 μ k r) := by
  have hP : 0 < r ^ (2 * μ) := rpow_pos_of_pos hr _
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hP0 : ((r ^ (2 * μ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have e2 : r ^ (2 * μ + 2) = r ^ (2 * μ) * r ^ 2 := by
    rw [rpow_add hr, rpow_two]
  rw [helmOutgoing, integral_Ioi_div _ hr]
  have hint : ∀ τ ∈ Ioi (0 : ℝ), outgoingExp r k (τ / r) * outgoingBase 1 k (τ / r) ^ (μ : ℂ) =
      (((r ^ (2 * μ))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) *
        ((rexp (-τ) : ℂ) * outgoingBase 1 (k * r) τ ^ (μ : ℂ)) := by
    intro τ _
    rw [outgoingExp_div hr, outgoingBase_div_eq_zero hr,
      ofReal_mul_cpow (by positivity), cpow_inv_sq hr]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_const_mul, ← originInt0,
    Complex.real_smul, e2]
  set Q := originInt0 μ k r
  set E := Complex.exp ((k * r : ℝ) * I)
  push_cast
  field_simp

/-- `(τ²)^μ = τ^{2μ}` for `τ > 0`, as the limit of the base at `r = 0`. -/
private theorem outgoingBase_zero_cpow {τ : ℝ} (hτ : 0 < τ) (μ : ℝ) :
    outgoingBase 1 0 τ ^ (μ : ℂ) = ((τ ^ (2 * μ) : ℝ) : ℂ) := by
  have : outgoingBase 1 0 τ = ((τ ^ 2 : ℝ) : ℂ) := by simp [outgoingBase]
  rw [this, ← Complex.ofReal_cpow (by positivity), ← rpow_natCast, ← rpow_mul hτ.le]
  norm_num

private theorem continuousAt_outgoingBase_cpow_zero {τ : ℝ} (hτ : 0 < τ) (μ k : ℝ) :
    ContinuousAt (fun r : ℝ => outgoingBase 1 (k * r) τ ^ (μ : ℂ)) 0 := by
  refine ContinuousAt.cpow ?_ continuousAt_const ?_
  · unfold outgoingBase; fun_prop
  · rw [Complex.mem_slitPlane_iff, outgoingBase_re]; left; positivity

/-- **`∫₀^∞ (τ − ikr) e^{−τ} (τ² − 2ikrτ)^μ dτ → Γ(2μ + 2)`** as `r → 0⁺`. -/
private theorem tendsto_originInt (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) :
    Tendsto (originInt μ k) (𝓝[>] 0) (𝓝 (Real.Gamma (2 * μ + 2) : ℂ)) := by
  obtain ⟨A, B, m, hA, hB, hw⟩ := exists_rpow_le_add (1 + μ) (c := 2 * |k|) (by positivity)
  have hlim : (Real.Gamma (2 * μ + 2) : ℂ) = ∫ τ in Ioi (0 : ℝ),
      ((τ : ℂ) - ((k * 0 : ℝ) : ℂ) * I) * (rexp (-τ) : ℂ) * ((τ ^ (2 * μ) : ℝ) : ℂ) := by
    rw [Real.Gamma_eq_integral (by linarith), ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, sub_zero]
    have : τ ^ (2 * μ + 2 - 1) = τ * τ ^ (2 * μ) := by
      rw [show 2 * μ + 2 - 1 = 1 + 2 * μ by ring, rpow_add hτ, rpow_one]
    rw [this]; push_cast; ring
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ => rexp (-τ) * (τ ^ μ * (A + B * τ ^ m))) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hkr : k * r ≠ 0 := mul_ne_zero hk hr.ne'
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((by fun_prop : Continuous fun τ : ℝ => ((τ : ℂ) - ((k * r : ℝ) : ℂ) * I) *
      (rexp (-τ) : ℂ)).continuousOn).mul (continuousOn_outgoingBase_cpow μ hkr)
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
      Complex.norm_cpow_real, norm_outgoingBase hτ.le, mul_rpow hτ.le (norm_nonneg _)]
    set X := ‖(((1 * τ : ℝ) : ℂ)) - ((2 * (k * r) : ℝ) : ℂ) * I‖
    have hXτ : τ ≤ X := by
      have := norm_sub_I_mul_ge_re (x := 1 * τ) (y := 2 * (k * r))
      have h1 : |1 * τ| = τ := by rw [one_mul, abs_of_pos hτ]
      linarith
    have hX : 0 < X := hτ.trans_le hXτ
    have hY : ‖(τ : ℂ) - ((k * r : ℝ) : ℂ) * I‖ ≤ X := by
      have h1 : ‖(τ : ℂ) - ((k * r : ℝ) : ℂ) * I‖ ^ 2 = τ ^ 2 + (k * r) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have h2 : X ^ 2 = τ ^ 2 + (2 * (k * r)) ^ 2 := by
        simp only [X]; rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have h3 : ‖(τ : ℂ) - ((k * r : ℝ) : ℂ) * I‖ ^ 2 ≤ X ^ 2 := by
        rw [h1, h2]; nlinarith [sq_nonneg (k * r)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hX.le two_ne_zero).1 h3
    have hXhi : X ≤ τ + 2 * |k| := by
      have := norm_sub_I_mul_le (x := 1 * τ) (y := 2 * (k * r))
      have h1 : |1 * τ| = τ := by rw [one_mul, abs_of_pos hτ]
      have h2 : |2 * (k * r)| ≤ 2 * |k| := by
        rw [abs_mul, abs_mul, abs_two, abs_of_pos hr0]; nlinarith [abs_nonneg k]
      linarith
    have hX1 : ‖(τ : ℂ) - ((k * r : ℝ) : ℂ) * I‖ * X ^ μ ≤ X ^ (1 + μ) := by
      rw [rpow_add hX, rpow_one]
      exact mul_le_mul_of_nonneg_right hY (rpow_nonneg hX.le _)
    have hX2 : X ^ (1 + μ) ≤ (τ + 2 * |k|) ^ (1 + μ) := rpow_le_rpow hX.le hXhi (by linarith)
    have hX3 := hw τ (τ + 2 * |k|) hτ.le (by linarith) le_rfl
    have he : 0 < rexp (-τ) := exp_pos _
    have hτμ : 0 < τ ^ μ := rpow_pos_of_pos hτ _
    calc ‖(τ : ℂ) - ((k * r : ℝ) : ℂ) * I‖ * rexp (-τ) * (τ ^ μ * X ^ μ)
        = rexp (-τ) * τ ^ μ * (‖(τ : ℂ) - ((k * r : ℝ) : ℂ) * I‖ * X ^ μ) := by ring
      _ ≤ rexp (-τ) * τ ^ μ * (A + B * τ ^ m) := by
          gcongr
          linarith
      _ = _ := by ring
  · exact (integrableOn_bound (A := A) (B := B) (m := m) hμ one_pos).congr_fun
      (fun τ _ => by simp only [one_mul]; ring) measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    have hc : ContinuousAt (fun r : ℝ => ((τ : ℂ) - ((k * r : ℝ) : ℂ) * I) * (rexp (-τ) : ℂ) *
        outgoingBase 1 (k * r) τ ^ (μ : ℂ)) 0 :=
      ((by fun_prop : Continuous fun r : ℝ => ((τ : ℂ) - ((k * r : ℝ) : ℂ) * I) *
        (rexp (-τ) : ℂ)).continuousAt).mul (continuousAt_outgoingBase_cpow_zero hτ μ k)
    have e : ((τ : ℂ) - ((k * 0 : ℝ) : ℂ) * I) * (rexp (-τ) : ℂ) * ((τ ^ (2 * μ) : ℝ) : ℂ) =
        ((τ : ℂ) - ((k * 0 : ℝ) : ℂ) * I) * (rexp (-τ) : ℂ) *
          outgoingBase 1 (k * 0) τ ^ (μ : ℂ) := by
      rw [mul_zero, outgoingBase_zero_cpow hτ μ]
    rw [e]
    exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-! ## The behaviour at the origin -/

/-- **`r^{2μ+2} g'(r) → −Γ(2μ + 2)`** as `r → 0⁺`. -/
theorem tendsto_rpow_mul_helmOutgoingDeriv (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) :
    Tendsto (fun r : ℝ => ((r ^ (2 * μ + 2) : ℝ) : ℂ) * helmOutgoingDeriv μ k r) (𝓝[>] 0)
      (𝓝 (-(Real.Gamma (2 * μ + 2) : ℂ))) := by
  have hE : Tendsto (fun r : ℝ => Complex.exp ((k * r : ℝ) * I)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun r : ℝ => Complex.exp ((k * r : ℝ) * I) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := ((hE.mul (tendsto_originInt μ hk hμ)).neg)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (rpow_mul_helmOutgoingDeriv_eq μ k hr).symm

/-- **`r^{2μ+2} g(r) → 0`** as `r → 0⁺`. -/
theorem tendsto_rpow_mul_helmOutgoing (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) :
    Tendsto (fun r : ℝ => ((r ^ (2 * μ + 2) : ℝ) : ℂ) * helmOutgoing μ k r) (𝓝[>] 0) (𝓝 0) := by
  set m := ⌈μ⌉₊
  have hk2 : 0 < 2 * |k| := by positivity
  set A' : ℝ := 1 + 2 ^ (m - 1) * (2 * |k|) ^ m
  set B' : ℝ := 2 ^ (m - 1)
  set I1 := ∫ τ in Ioi (0 : ℝ), τ ^ μ * (1 + 0 * τ ^ m) * rexp (-(1 * τ))
  set I2 := ∫ τ in Ioi (0 : ℝ), τ ^ μ * (A' + B' * τ ^ m) * rexp (-(1 * τ))
  have hint1 := integrableOn_bound (A := 1) (B := 0) (m := m) hμ one_pos
  have hint2 := integrableOn_bound (A := A') (B := B') (m := m) hμ one_pos
  have hQ : ∀ r ∈ Ioc (0 : ℝ) 1, ‖originInt0 μ k r‖ ≤ (2 * |k|) ^ μ * r ^ μ * I1 + I2 := by
    intro r ⟨hr0, hr1⟩
    have hb : ∀ τ ∈ Ioi (0 : ℝ), ‖(rexp (-τ) : ℂ) * outgoingBase 1 (k * r) τ ^ (μ : ℂ)‖ ≤
        (2 * |k|) ^ μ * r ^ μ * (τ ^ μ * (1 + 0 * τ ^ m) * rexp (-(1 * τ))) +
          τ ^ μ * (A' + B' * τ ^ m) * rexp (-(1 * τ)) := by
      intro τ (hτ : 0 < τ)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
        Complex.norm_cpow_real, norm_outgoingBase hτ.le, mul_rpow hτ.le (norm_nonneg _)]
      set X := ‖(((1 * τ : ℝ) : ℂ)) - ((2 * (k * r) : ℝ) : ℂ) * I‖
      have hlo : 2 * |k| * r ≤ X := by
        have := norm_sub_I_mul_ge (x := 1 * τ) (y := 2 * (k * r))
        have h2 : |2 * (k * r)| = 2 * |k| * r := by
          rw [abs_mul, abs_mul, abs_two, abs_of_pos hr0]; ring
        linarith
      have hhi : X ≤ τ + 2 * |k| := by
        have := norm_sub_I_mul_le (x := 1 * τ) (y := 2 * (k * r))
        have h1 : |1 * τ| = τ := by rw [one_mul, abs_of_pos hτ]
        have h2 : |2 * (k * r)| ≤ 2 * |k| := by
          rw [abs_mul, abs_mul, abs_two, abs_of_pos hr0]; nlinarith [abs_nonneg k]
        linarith
      have h1 := rpow_le_of_mem_Icc (by positivity) hlo hhi (Nat.le_ceil μ)
      have h2 := add_pow_le hτ.le hk2.le m
      rw [mul_rpow (by positivity) hr0.le] at h1
      have he : 0 < rexp (-τ) := exp_pos _
      have hτμ : 0 < τ ^ μ := rpow_pos_of_pos hτ _
      have : X ^ μ ≤ (2 * |k|) ^ μ * r ^ μ + A' + B' * τ ^ m := by
        simp only [A', B']; nlinarith
      simp only [one_mul, zero_mul, add_zero, mul_one]
      calc rexp (-τ) * (τ ^ μ * X ^ μ) ≤
          rexp (-τ) * (τ ^ μ * ((2 * |k|) ^ μ * r ^ μ + A' + B' * τ ^ m)) := by gcongr
        _ = _ := by ring
    calc ‖originInt0 μ k r‖ ≤ ∫ τ in Ioi (0 : ℝ),
        ((2 * |k|) ^ μ * r ^ μ * (τ ^ μ * (1 + 0 * τ ^ m) * rexp (-(1 * τ))) +
          τ ^ μ * (A' + B' * τ ^ m) * rexp (-(1 * τ))) :=
          norm_integral_le_of_norm_le ((hint1.const_mul _).add hint2)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
      _ = _ := by rw [integral_add (hint1.const_mul _) hint2, integral_const_mul]
  have hlim : Tendsto (fun r : ℝ => (2 * |k|) ^ μ * I1 * r ^ (1 + μ) + I2 * r) (𝓝[>] 0)
      (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (1 + μ)) (𝓝[>] 0) (𝓝 0) := by
      have := (continuousAt_rpow_const 0 (1 + μ) (Or.inr (by linarith))).tendsto
      rw [zero_rpow (by linarith)] at this
      exact this.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using (h1.const_mul ((2 * |k|) ^ μ * I1)).add (h2.const_mul I2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
  rw [rpow_mul_helmOutgoing_eq μ k hr0, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := hQ r ⟨hr0, hr1⟩
  have e : r ^ (1 + μ) = r * r ^ μ := by rw [rpow_add hr0, rpow_one]
  rw [e]
  nlinarith

/-! ## The behaviour at infinity -/

/-- The integral at infinity: `∫₀^∞ e^{−τ} (aτ² − 2ikτ)^μ dτ`, `a = 1/r`. -/
private def infInt (μ k a : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), (rexp (-τ) : ℂ) * outgoingBase a k τ ^ (μ : ℂ)

/-- The integral of the radiation condition: `∫₀^∞ τ e^{−τ} (aτ² − 2ikτ)^μ dτ`. -/
private def infInt1 (μ k a : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), (τ : ℂ) * (rexp (-τ) : ℂ) * outgoingBase a k τ ^ (μ : ℂ)

/-- **The amplitude** `(−2ik)^μ Γ(μ + 1)` of `g` at infinity. -/
def helmOutgoingAmp (μ k : ℝ) : ℂ := (-(2 * (k : ℂ) * I)) ^ (μ : ℂ) * Real.Gamma (μ + 1)

private theorem continuousOn_outgoingBase_cpow' (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (a : ℝ) :
    ContinuousOn (fun t : ℝ => outgoingBase a k t ^ (μ : ℂ)) (Ioi 0) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.cpow ?_ continuousAt_const (outgoingBase_mem_slitPlane hk ht)
  unfold outgoingBase
  fun_prop

private theorem integrableOn_infInt (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) (j : ℕ)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun τ : ℝ => (τ : ℂ) ^ j * (rexp (-τ) : ℂ) * outgoingBase a k τ ^ (μ : ℂ))
      (Ioi 0) := by
  obtain ⟨A, B, m, hA, hB, hw⟩ := exists_norm_outgoingBase_cpow_le μ hk
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => (τ : ℂ) ^ j * (rexp (-τ) : ℂ) *
      outgoingBase a k τ ^ (μ : ℂ)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ((by fun_prop : Continuous fun τ : ℝ => (τ : ℂ) ^ j *
      (rexp (-τ) : ℂ)).continuousOn).mul (continuousOn_outgoingBase_cpow' μ hk a)
  refine (integrableOn_bound (A := A) (B := B) (m := m) (q := μ + j)
    (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith) one_pos).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hτ.le, Real.norm_of_nonneg (exp_pos _).le, rpow_add hτ, rpow_natCast,
    one_mul]
  have := hw a ha τ hτ
  have he : 0 < rexp (-τ) := exp_pos _
  calc τ ^ j * rexp (-τ) * ‖outgoingBase a k τ ^ (μ : ℂ)‖
      ≤ τ ^ j * rexp (-τ) * (τ ^ μ * (A + B * τ ^ m)) := by gcongr
    _ = _ := by ring

private theorem infInt_zero (μ : ℝ) (hμ : -1 < μ) (k : ℝ) :
    infInt μ k 0 = helmOutgoingAmp μ k := by
  rw [infInt, helmOutgoingAmp, Real.Gamma_eq_integral (by linarith), ← integral_complex_ofReal,
    mul_comm ((-(2 * (k : ℂ) * I)) ^ (μ : ℂ)), ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
  have : outgoingBase 0 k τ = (τ : ℂ) * (-(2 * (k : ℂ) * I)) := by
    simp only [outgoingBase]; push_cast; ring
  rw [this, ofReal_mul_cpow hτ, add_sub_cancel_right, ← Complex.ofReal_cpow hτ.le]
  push_cast
  ring

/-- `‖∫ e^{−τ}[(aτ² − 2ikτ)^μ − (−2ikτ)^μ]‖ ≤ Ca` for `0 ≤ a ≤ 1`. -/
private theorem exists_norm_infInt_sub_le (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) :
    ∃ C : ℝ, ∀ a ∈ Icc (0 : ℝ) 1, ‖infInt μ k a - infInt μ k 0‖ ≤ C * a := by
  obtain ⟨A, B, m, hA, hB, hw⟩ := exists_norm_outgoingBase_cpow_le (μ - 1) hk
  set D : ℝ → ℝ := fun τ => τ ^ (μ + 1) * (|μ| * A + |μ| * B * τ ^ m) * rexp (-(1 * τ))
  have hD : IntegrableOn D (Ioi 0) := integrableOn_bound (by linarith) one_pos
  refine ⟨∫ τ in Ioi (0 : ℝ), D τ, fun a ha => ?_⟩
  have hint : ∀ b ∈ Icc (0 : ℝ) 1, IntegrableOn
      (fun τ : ℝ => (rexp (-τ) : ℂ) * outgoingBase b k τ ^ (μ : ℂ)) (Ioi 0) := fun b hb => by
    simpa using integrableOn_infInt μ hk hμ 0 hb
  rw [infInt, infInt, ← integral_sub (hint a ha) (hint 0 ⟨le_rfl, zero_le_one⟩),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hD.mul_const a)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_))
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  -- the mean value theorem in `a`
  have hderiv : ∀ b ∈ Icc (0 : ℝ) a, HasDerivWithinAt (fun b : ℝ => outgoingBase b k τ ^ (μ : ℂ))
      ((μ : ℂ) * outgoingBase b k τ ^ ((μ : ℂ) - 1) * ((τ ^ 2 : ℝ) : ℂ)) (Icc 0 a) b := by
    intro b _
    have hb : HasDerivAt (fun b : ℝ => outgoingBase b k τ) ((τ ^ 2 : ℝ) : ℂ) b := by
      have h := ((hasDerivAt_id' b).mul_const (τ ^ 2)).ofReal_comp.sub_const
        (((2 * k * τ : ℝ) : ℂ) * I)
      convert h using 1
      · funext x; simp only [outgoingBase]
      · simp
    exact ((Complex.hasStrictDerivAt_cpow_const (c := (μ : ℂ))
      (outgoingBase_mem_slitPlane hk hτ)).hasDerivAt.comp b hb).hasDerivWithinAt
  have hbound : ∀ b ∈ Ico (0 : ℝ) a,
      ‖(μ : ℂ) * outgoingBase b k τ ^ ((μ : ℂ) - 1) * ((τ ^ 2 : ℝ) : ℂ)‖ ≤
        τ ^ (μ + 1) * (|μ| * A + |μ| * B * τ ^ m) := by
    intro b hb
    have h := hw b ⟨hb.1, hb.2.le.trans ha.2⟩ τ hτ
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    have e : ((μ : ℂ) - 1) = ((μ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    have e2 : τ ^ (μ + 1) = τ ^ (μ - 1) * τ ^ 2 := by
      rw [← rpow_natCast, ← rpow_add hτ]; congr 1; push_cast; ring
    rw [e2]
    calc |μ| * ‖outgoingBase b k τ ^ ((μ - 1 : ℝ) : ℂ)‖ * τ ^ 2
        ≤ |μ| * (τ ^ (μ - 1) * (A + B * τ ^ m)) * τ ^ 2 := by gcongr
      _ = _ := by ring
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound a ⟨ha.1, le_rfl⟩
  rw [sub_zero] at hmvt
  have he : 0 < rexp (-τ) := exp_pos _
  simp only [D, one_mul]
  calc rexp (-τ) * ‖outgoingBase a k τ ^ (μ : ℂ) - outgoingBase 0 k τ ^ (μ : ℂ)‖
      ≤ rexp (-τ) * (τ ^ (μ + 1) * (|μ| * A + |μ| * B * τ ^ m) * a) := by gcongr
    _ = _ := by ring

private theorem helmOutgoing_eq_infInt (μ k : ℝ) {r : ℝ} (hr : 0 < r) :
    helmOutgoing μ k r =
      (((r ^ (1 + μ))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) * infInt μ k r⁻¹ := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hP : 0 < r ^ μ := rpow_pos_of_pos hr _
  have hP0 : ((r ^ μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [helmOutgoing, integral_Ioi_div _ hr]
  have hint : ∀ τ ∈ Ioi (0 : ℝ), outgoingExp r k (τ / r) * outgoingBase 1 k (τ / r) ^ (μ : ℂ) =
      (((r ^ μ)⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) *
        ((rexp (-τ) : ℂ) * outgoingBase r⁻¹ k τ ^ (μ : ℂ)) := by
    intro τ _
    rw [outgoingExp_div hr, outgoingBase_div_eq_infty hr,
      ofReal_mul_cpow (by positivity), cpow_inv hr]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_const_mul, ← infInt,
    Complex.real_smul, rpow_add hr, rpow_one]
  set Q := infInt μ k r⁻¹
  set E := Complex.exp ((k * r : ℝ) * I)
  push_cast
  field_simp

private theorem helmOutgoingDeriv_sub_eq_infInt1 (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ)
    {r : ℝ} (hr : 0 < r) :
    helmOutgoingDeriv μ k r - (k : ℂ) * I * helmOutgoing μ k r =
      -((((r ^ (2 + μ))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) * infInt1 μ k r⁻¹) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hP : 0 < r ^ μ := rpow_pos_of_pos hr _
  have hP0 : ((r ^ μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have h1 : helmOutgoingDeriv μ k r - (k : ℂ) * I * helmOutgoing μ k r =
      ∫ t in Ioi (0 : ℝ), -((t : ℂ) * outgoingExp r k t * outgoingBase 1 k t ^ (μ : ℂ)) := by
    rw [helmOutgoingDeriv, helmOutgoing, ← integral_const_mul, ← integral_sub]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring
    · exact IntegrableOn.congr_fun (integrableOn_moment μ hk hμ 1 hr).neg
        (fun t _ => by simp only [pow_one, Pi.neg_apply]; ring) measurableSet_Ioi
    · exact IntegrableOn.congr_fun ((integrableOn_moment μ hk hμ 0 hr).const_mul ((k : ℂ) * I))
        (fun t _ => by simp only [pow_zero]; ring) measurableSet_Ioi
  rw [h1, integral_Ioi_div _ hr]
  have hint : ∀ τ ∈ Ioi (0 : ℝ), -((((τ / r : ℝ)) : ℂ) * outgoingExp r k (τ / r) *
      outgoingBase 1 k (τ / r) ^ (μ : ℂ)) =
      -((((r ^ μ)⁻¹ : ℝ) : ℂ) * (r : ℂ)⁻¹ * Complex.exp ((k * r : ℝ) * I) *
        ((τ : ℂ) * (rexp (-τ) : ℂ) * outgoingBase r⁻¹ k τ ^ (μ : ℂ))) := by
    intro τ _
    rw [outgoingExp_div hr, outgoingBase_div_eq_infty hr,
      ofReal_mul_cpow (by positivity), cpow_inv hr]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_neg, integral_const_mul, ← infInt1,
    Complex.real_smul, rpow_add hr, rpow_two]
  set Q := infInt1 μ k r⁻¹
  set E := Complex.exp ((k * r : ℝ) * I)
  push_cast
  field_simp

/-- **The asymptotics at infinity**: `‖g(r) − (−2ik)^μ Γ(μ + 1) r^{−(μ+1)} e^{ikr}‖ ≤ C r^{−(μ+2)}`
for `r ≥ 1`. -/
theorem exists_norm_helmOutgoing_sub_le (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → ‖helmOutgoing μ k r - helmOutgoingAmp μ k *
      (((r ^ (μ + 1))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I)‖ ≤ C * (r ^ (μ + 2))⁻¹ := by
  obtain ⟨C, hC⟩ := exists_norm_infInt_sub_le μ hk hμ
  refine ⟨C, fun r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have ha : r⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 hr0.le, inv_le_one_of_one_le₀ hr⟩
  rw [helmOutgoing_eq_infInt μ k hr0, ← infInt_zero μ hμ k, add_comm 1 μ]
  have e : (((r ^ (μ + 1))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) * infInt μ k r⁻¹ -
      infInt μ k 0 * (((r ^ (μ + 1))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) =
      (((r ^ (μ + 1))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I) *
        (infInt μ k r⁻¹ - infInt μ k 0) := by ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (by positivity)]
  have h := hC r⁻¹ ha
  have e2 : (r ^ (μ + 2))⁻¹ = (r ^ (μ + 1))⁻¹ * r⁻¹ := by
    rw [show μ + 2 = (μ + 1) + 1 by ring, rpow_add hr0, rpow_one, mul_inv]
  rw [e2]
  have hp : 0 ≤ (r ^ (μ + 1))⁻¹ := by positivity
  calc (r ^ (μ + 1))⁻¹ * ‖infInt μ k r⁻¹ - infInt μ k 0‖ ≤ (r ^ (μ + 1))⁻¹ * (C * r⁻¹) := by
        gcongr
    _ = _ := by ring

/-- **The Sommerfeld radiation condition**: `‖g'(r) − ik g(r)‖ ≤ C r^{−(μ+2)}` for `r ≥ 1`. -/
theorem exists_norm_helmOutgoingDeriv_sub_le (μ : ℝ) {k : ℝ} (hk : k ≠ 0) (hμ : -1 < μ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ‖helmOutgoingDeriv μ k r - (k : ℂ) * I * helmOutgoing μ k r‖ ≤ C * (r ^ (μ + 2))⁻¹ := by
  obtain ⟨A, B, m, hA, hB, hw⟩ := exists_norm_outgoingBase_cpow_le μ hk
  set D : ℝ → ℝ := fun τ => τ ^ (μ + 1) * (A + B * τ ^ m) * rexp (-(1 * τ))
  have hD : IntegrableOn D (Ioi 0) := integrableOn_bound (by linarith) one_pos
  refine ⟨∫ τ in Ioi (0 : ℝ), D τ, fun r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have ha : r⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨inv_nonneg.2 hr0.le, inv_le_one_of_one_le₀ hr⟩
  rw [helmOutgoingDeriv_sub_eq_infInt1 μ hk hμ hr0, norm_neg, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by positivity),
    add_comm 2 μ, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine norm_integral_le_of_norm_le hD
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ (hτ : 0 < τ) => ?_))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hτ.le,
    Real.norm_of_nonneg (exp_pos _).le]
  have h := hw r⁻¹ ha τ hτ
  have e : τ ^ (μ + 1) = τ * τ ^ μ := by rw [add_comm, rpow_add hτ, rpow_one]
  simp only [D, e, one_mul]
  have he : 0 < rexp (-τ) := exp_pos _
  calc τ * rexp (-τ) * ‖outgoingBase r⁻¹ k τ ^ (μ : ℂ)‖
      ≤ τ * rexp (-τ) * (τ ^ μ * (A + B * τ ^ m)) := by gcongr
    _ = _ := by ring

/-! ## The outgoing fundamental radial solution in `ℝ^{N+1}` -/

/-- **The outgoing radial solution in `ℝ^{N+1}`**, normalized: `g/Γ(N)` with `μ = (N − 2)/2`,
the radial profile of the outgoing fundamental solution of `Δ + k²` up to the area of the unit
sphere. -/
def helmRadialOut (N : ℕ) (k r : ℝ) : ℂ := helmOutgoing (((N : ℝ) - 2) / 2) k r / Real.Gamma N

/-- Its derivative. -/
def helmRadialOutDeriv (N : ℕ) (k r : ℝ) : ℂ :=
  helmOutgoingDeriv (((N : ℝ) - 2) / 2) k r / Real.Gamma N

private theorem two_mul_add_two (N : ℕ) : 2 * (((N : ℝ) - 2) / 2) + 2 = N := by ring

private theorem neg_one_lt (N : ℕ) (hN : 1 ≤ N) : -1 < ((N : ℝ) - 2) / 2 := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

private theorem gamma_ne_zero (N : ℕ) (hN : 1 ≤ N) : (Real.Gamma N : ℂ) ≠ 0 := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  exact_mod_cast (Real.Gamma_pos_of_pos this).ne'

/-- **The normalized outgoing solution**: the radial Helmholtz equation
`g'' + (N/r) g' + k² g = 0` on `(0, ∞)`, `r^N g'(r) → −1` and `r^N g(r) → 0` as `r → 0⁺`, the
normalization of `ClassicalAnalysis.exists_radial_singular_global`. -/
theorem helmRadialOut_spec (N : ℕ) (hN : 1 ≤ N) {k : ℝ} (hk : k ≠ 0) :
    (∀ r ∈ Ioi (0 : ℝ), HasDerivAt (helmRadialOut N k) (helmRadialOutDeriv N k r) r ∧
      HasDerivAt (helmRadialOutDeriv N k)
        (-(((N : ℝ) / r : ℝ) : ℂ) * helmRadialOutDeriv N k r -
          ((k ^ 2 : ℝ) : ℂ) * helmRadialOut N k r) r) ∧
    Tendsto (fun r : ℝ => ((r ^ N : ℝ) : ℂ) * helmRadialOutDeriv N k r) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun r : ℝ => ((r ^ N : ℝ) : ℂ) * helmRadialOut N k r) (𝓝[>] 0) (𝓝 0) := by
  set μ : ℝ := ((N : ℝ) - 2) / 2
  have hμ := neg_one_lt N hN
  have hΓ := gamma_ne_zero N hN
  refine ⟨fun r (hr : 0 < r) => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (hasDerivAt_helmOutgoing μ hk hμ hr).div_const _
  · have h := (hasDerivAt_helmOutgoingDeriv μ hk hμ hr).div_const (Real.Gamma N : ℂ)
    convert h using 1
    · rfl
    · simp only [helmRadialOut, helmRadialOutDeriv]
      have e : (2 * (μ : ℂ) + 2) = (N : ℂ) := by simp only [μ]; push_cast; ring
      rw [e]
      push_cast
      ring
  · have h := (tendsto_rpow_mul_helmOutgoingDeriv μ hk hμ).div_const (Real.Gamma N : ℂ)
    rw [two_mul_add_two, neg_div, div_self hΓ] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [rpow_natCast, helmRadialOutDeriv, mul_div_assoc]
  · have h := (tendsto_rpow_mul_helmOutgoing μ hk hμ).div_const (Real.Gamma N : ℂ)
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have e : r ^ (2 * μ + 2) = r ^ N := by simp only [μ]; rw [two_mul_add_two, rpow_natCast]
    rw [e, helmRadialOut, mul_div_assoc]

private theorem hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

private theorem hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).im) f'.im x := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h

/-- **The real part is a singular solution**: `Re g` solves the radial equation with
`r^N (Re g)' → −1`, `r^N Re g → 0`, exactly the specification of
`ClassicalAnalysis.exists_radial_singular_global`. -/
theorem helmRadialOut_re_spec (N : ℕ) (hN : 1 ≤ N) {k : ℝ} (hk : k ≠ 0) :
    (∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => (helmRadialOut N k r).re)
        (helmRadialOutDeriv N k r).re r ∧
      HasDerivAt (fun r => (helmRadialOutDeriv N k r).re)
        (-(N / r) * (helmRadialOutDeriv N k r).re - k ^ 2 * (helmRadialOut N k r).re) r) ∧
    Tendsto (fun r : ℝ => r ^ N * (helmRadialOutDeriv N k r).re) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (fun r : ℝ => r ^ N * (helmRadialOut N k r).re) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hd, h1, h2⟩ := helmRadialOut_spec N hN hk
  refine ⟨fun r hr => ⟨hasDerivAt_re (hd r hr).1, ?_⟩, ?_, ?_⟩
  · have h := hasDerivAt_re (hd r hr).2
    simp only [Complex.sub_re, neg_mul, Complex.neg_re, Complex.re_ofReal_mul] at h
    convert h using 1
    ring
  · have h := (Complex.continuous_re.tendsto _).comp h1
    simp only [Function.comp_def, Complex.re_ofReal_mul] at h
    simpa using h
  · have h := (Complex.continuous_re.tendsto _).comp h2
    simp only [Function.comp_def, Complex.re_ofReal_mul] at h
    simpa using h

/-- **The imaginary part is a regular solution**: `Im g` solves the radial equation with
`r^N (Im g)' → 0`, `r^N Im g → 0`. -/
theorem helmRadialOut_im_spec (N : ℕ) (hN : 1 ≤ N) {k : ℝ} (hk : k ≠ 0) :
    (∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r => (helmRadialOut N k r).im)
        (helmRadialOutDeriv N k r).im r ∧
      HasDerivAt (fun r => (helmRadialOutDeriv N k r).im)
        (-(N / r) * (helmRadialOutDeriv N k r).im - k ^ 2 * (helmRadialOut N k r).im) r) ∧
    Tendsto (fun r : ℝ => r ^ N * (helmRadialOutDeriv N k r).im) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ => r ^ N * (helmRadialOut N k r).im) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hd, h1, h2⟩ := helmRadialOut_spec N hN hk
  refine ⟨fun r hr => ⟨hasDerivAt_im (hd r hr).1, ?_⟩, ?_, ?_⟩
  · have h := hasDerivAt_im (hd r hr).2
    simp only [Complex.sub_im, neg_mul, Complex.neg_im, Complex.im_ofReal_mul] at h
    convert h using 1
    ring
  · have h := (Complex.continuous_im.tendsto _).comp h1
    simp only [Function.comp_def, Complex.im_ofReal_mul] at h
    simpa using h
  · have h := (Complex.continuous_im.tendsto _).comp h2
    simp only [Function.comp_def, Complex.im_ofReal_mul] at h
    simpa using h

/-- **Decay and radiation** in `ℝ^{N+1}`: for `r ≥ 1`, `‖g(r)‖ ≤ C r^{−N/2}` and
`‖g'(r) − ik g(r)‖ ≤ C r^{−(N/2 + 1)}`: the outgoing solution satisfies the Sommerfeld radiation
condition. -/
theorem helmRadialOut_decay (N : ℕ) (hN : 1 ≤ N) {k : ℝ} (hk : k ≠ 0) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ‖helmRadialOut N k r‖ ≤ C * (r ^ ((N : ℝ) / 2))⁻¹ ∧
      ‖helmRadialOutDeriv N k r - (k : ℂ) * I * helmRadialOut N k r‖ ≤
        C * (r ^ ((N : ℝ) / 2 + 1))⁻¹ := by
  set μ : ℝ := ((N : ℝ) - 2) / 2
  have hμ := neg_one_lt N hN
  have hΓ := gamma_ne_zero N hN
  obtain ⟨C₁, hC₁⟩ := exists_norm_helmOutgoing_sub_le μ hk hμ
  obtain ⟨C₂, hC₂⟩ := exists_norm_helmOutgoingDeriv_sub_le μ hk hμ
  have e1 : μ + 1 = (N : ℝ) / 2 := by simp only [μ]; ring
  have e2 : μ + 2 = (N : ℝ) / 2 + 1 := by simp only [μ]; ring
  refine ⟨(‖helmOutgoingAmp μ k‖ + |C₁| + |C₂|) / ‖(Real.Gamma N : ℂ)‖, fun r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hG : 0 < ‖(Real.Gamma N : ℂ)‖ := norm_pos_iff.2 hΓ
  have hp1 : 0 < r ^ (μ + 1) := rpow_pos_of_pos hr0 _
  have hp12 : (r ^ (μ + 2))⁻¹ ≤ (r ^ (μ + 1))⁻¹ :=
    inv_anti₀ hp1 (rpow_le_rpow_of_exponent_le hr (by linarith))
  rw [← e2, ← e1]
  constructor
  · have h := hC₁ r hr
    have hamp : ‖helmOutgoingAmp μ k * (((r ^ (μ + 1))⁻¹ : ℝ) : ℂ) *
        Complex.exp ((k * r : ℝ) * I)‖ = ‖helmOutgoingAmp μ k‖ * (r ^ (μ + 1))⁻¹ := by
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have htri := norm_le_insert' (helmOutgoing μ k r) (helmOutgoingAmp μ k *
      (((r ^ (μ + 1))⁻¹ : ℝ) : ℂ) * Complex.exp ((k * r : ℝ) * I))
    rw [helmRadialOut, norm_div, div_le_iff₀ hG]
    have : C₁ * (r ^ (μ + 2))⁻¹ ≤ |C₁| * (r ^ (μ + 1))⁻¹ :=
      mul_le_mul (le_abs_self _) hp12 (by positivity) (abs_nonneg _)
    have key : ‖helmOutgoing μ k r‖ ≤ (‖helmOutgoingAmp μ k‖ + |C₁| + |C₂|) * (r ^ (μ + 1))⁻¹ := by
      nlinarith [abs_nonneg C₂, inv_pos.2 hp1]
    calc _ ≤ _ := key
      _ = _ := by field_simp
  · have h := hC₂ r hr
    rw [helmRadialOut, helmRadialOutDeriv, mul_div_assoc', ← sub_div, norm_div, div_le_iff₀ hG]
    have : C₂ * (r ^ (μ + 2))⁻¹ ≤ |C₂| * (r ^ (μ + 2))⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have key : ‖helmOutgoingDeriv μ k r - (k : ℂ) * I * helmOutgoing μ k r‖ ≤
        (‖helmOutgoingAmp μ k‖ + |C₁| + |C₂|) * (r ^ (μ + 2))⁻¹ := by
      nlinarith [abs_nonneg C₁, norm_nonneg (helmOutgoingAmp μ k),
        inv_pos.2 (rpow_pos_of_pos hr0 (μ + 2))]
    calc _ ≤ _ := key
      _ = _ := by field_simp

/-- **For `μ = 0` (dimension `3`)**: `g(r) = e^{ikr}/r`. -/
theorem helmOutgoing_zero (k : ℝ) {r : ℝ} (hr : 0 < r) :
    helmOutgoing 0 k r = Complex.exp ((k * r : ℝ) * I) / r := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hr
  simp only [sub_self, rpow_zero, one_mul, Real.Gamma_one, mul_one, rpow_one] at h
  have e : ∀ t ∈ Ioi (0 : ℝ), outgoingExp r k t * outgoingBase 1 k t ^ ((0 : ℝ) : ℂ) =
      Complex.exp ((k * r : ℝ) * I) * (rexp (-(r * t)) : ℂ) := by
    intro t _
    rw [Complex.ofReal_zero, Complex.cpow_zero, mul_one, outgoingExp, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [helmOutgoing, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_complex_ofReal, h]
  push_cast
  ring

/-- **The derivative decays like `r^{−N/2}`** for `r ≥ 1`. -/
theorem exists_norm_helmRadialOutDeriv_le (N : ℕ) (hN : 1 ≤ N) {k : ℝ} (hk : k ≠ 0) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → ‖helmRadialOutDeriv N k r‖ ≤ C * (r ^ ((N : ℝ) / 2))⁻¹ := by
  obtain ⟨C, hC⟩ := helmRadialOut_decay N hN hk
  refine ⟨C + |k| * C, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hC r hr
  have hr0 : 0 < r := one_pos.trans_le hr
  have hp : (r ^ ((N : ℝ) / 2 + 1))⁻¹ ≤ (r ^ ((N : ℝ) / 2))⁻¹ :=
    inv_anti₀ (rpow_pos_of_pos hr0 _) (rpow_le_rpow_of_exponent_le hr (by linarith))
  have hC0 : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (inv_pos.2 (rpow_pos_of_pos hr0 _))
  have htri : ‖helmRadialOutDeriv N k r‖ ≤
      ‖helmRadialOutDeriv N k r - (k : ℂ) * I * helmRadialOut N k r‖ +
        ‖(k : ℂ) * I * helmRadialOut N k r‖ := by
    linarith [norm_sub_norm_le (helmRadialOutDeriv N k r) ((k : ℂ) * I * helmRadialOut N k r)]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at htri
  have h3 : C * (r ^ ((N : ℝ) / 2 + 1))⁻¹ ≤ C * (r ^ ((N : ℝ) / 2))⁻¹ :=
    mul_le_mul_of_nonneg_left hp hC0
  nlinarith [abs_nonneg k]

end ClassicalAnalysis
