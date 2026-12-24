/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterTransformEntire
public import CliffordAnalysis.GeneralizedPower.FueterGaussian
public import ClassicalAnalysis.SpecialFunctions.ExpHalfSquareDivBound

/-!
# The Gaussian fundamental solution

[PS09, §5, pp. 12–13], for odd `m`, `K = (m − 1)/2`:

* `exp_half_sq_div_eq` — `exp(z²/2)/z = 1/z + H(z)` with `H(z) = (exp(z²/2) − 1)/z` entire, with
  real Taylor coefficients `cₙ` (`hasSum_gaussianFundamentalEntire`);
* `fueterTransform_exp_half_sq_div` — **[PS09, Proposition 3, first part]**: off the axis,
  `Ft[exp(z²/2)/z, 1] = (−1)ᴷ ((m − 1)!!)² (x̄/|x|^{m+1} + M(x))` with `M` an entire two-sided
  monogenic function;
* `fueterTransform_exp_half_sq_div_eq` — the explicit formula
  `Ft[exp(z²/2)/z, 1] = (m − 1)!! (D_r(K){e (x₀ cos(x₀r) + r sin(x₀r))/(x₀² + r²)}
  + ω D^r(K){e (x₀ sin(x₀r) − r cos(x₀r))/(x₀² + r²)})`, `e = exp((x₀² − r²)/2)`;
* `exists_bound_fueterTransform_exp_half_sq_div` — `Ft[exp(z²/2)/z, 1] = e (α + ωβ)` with `α`, `β`
  real and `|α + ωβ| ≤ C` for `|x₀| ≤ K'`, `r ≥ R`;
* `exists_bound_fueterTransform_exp_half_sq_div'` — **[PS09, Proposition 3, second part]**:
  `|Ft[exp(z²/2)/z, 1](x)| ≤ C exp(−r²/2)` there.

The bound is proved through the derivatives of `f(z) = exp(z²/2)/z`: off the axis `Ft[f, 1]` is
a combination of `f⁽ᵛ⁾(x₀ + ir)/r^{2K−ν}`, `ν ≤ K` (`fueterTransform_eqOn_sum`), and the Cauchy
estimate on circles of radius `R/(2(1 + |z|))` bounds `|f⁽ᵛ⁾(z)|` by `|exp(z²/2)|` times
`(1 + |z|)ᵛ` (`norm_iteratedDeriv_exp_half_sq_div_le`); the paper's route through (4)–(10) is
not needed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## `exp(z²/2)/z = 1/z + H(z)` -/

/-- The Taylor coefficients of `H(z) = (exp(z²/2) − 1)/z`: `c_{2j+1} = 1/(2^{j+1} (j+1)!)`. -/
def gaussianFundamentalCoeff (n : ℕ) : ℝ :=
  if Even n then 0 else 1 / (2 ^ ((n + 1) / 2) * ((n + 1) / 2).factorial)

/-- `H(z) = (exp(z²/2) − 1)/z`, entire (`0` at `0`). -/
def gaussianFundamentalEntire (z : ℂ) : ℂ := (Complex.exp (z ^ 2 / 2) - 1) / z

/-- **[PS09, p. 12]**: `H(z) = ∑ₙ cₙ zⁿ` with real `cₙ`. -/
theorem hasSum_gaussianFundamentalEntire (z : ℂ) :
    HasSum (fun n => (gaussianFundamentalCoeff n : ℂ) * z ^ n) (gaussianFundamentalEntire z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have : (fun n => (gaussianFundamentalCoeff n : ℂ) * (0 : ℂ) ^ n) = 0 := by
      funext n
      rcases n with _ | n
      · simp [gaussianFundamentalCoeff]
      · simp
    rw [this, gaussianFundamentalEntire, div_zero]
    exact hasSum_zero
  have hexp : HasSum (fun j => (z ^ 2 / 2) ^ j / (j.factorial : ℂ)) (Complex.exp (z ^ 2 / 2)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (z ^ 2 / 2)
  have hshift := (hasSum_nat_add_iff' 1).2 hexp
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hshift
  have hdiv := hshift.div_const z
  rw [← (show Function.Injective (fun j : ℕ => 2 * j + 1) from fun a b h => by simpa using h).hasSum_iff]
  · refine hdiv.congr_fun fun j => ?_
    have hodd : ¬Even (2 * j + 1) := by simp
    simp only [Function.comp, gaussianFundamentalCoeff]
    rw [ite_eq_right hodd, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
    push_cast
    rw [div_pow, ← pow_mul]
    field_simp
    ring
  · intro n hn
    have : Even n := by
      by_contra h
      obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.1 h
      exact hn ⟨j, rfl⟩
    simp [gaussianFundamentalCoeff, this]

private theorem differentiable_gaussianFundamentalEntire : Differentiable ℂ gaussianFundamentalEntire :=
  differentiable_of_forall_hasSum_pow hasSum_gaussianFundamentalEntire

/-- **[PS09, p. 12]**: `exp(z²/2)/z = 1/z + H(z)`. -/
theorem exp_half_sq_div_eq (z : ℂ) :
    Complex.exp (z ^ 2 / 2) / z = z⁻¹ + gaussianFundamentalEntire z := by
  rw [gaussianFundamentalEntire]; ring

/-! ## Proposition 3: the decomposition -/

/-- The entire part `M` of [PS09, Proposition 3]: the sum of Proposition 1 for
`H/((−1)ᴷ ((m − 1)!!)²)`. -/
def gaussianFundamentalRemainder (m : ℕ) : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  fueterEntireSeries m 0
    (fun n => ((-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) ^ 2)⁻¹ * gaussianFundamentalCoeff n) 1

private theorem hasSum_scaled (a : ℝ) (z : ℂ) :
    HasSum (fun n => ((a * gaussianFundamentalCoeff n : ℝ) : ℂ) * z ^ n)
      ((a : ℂ) * gaussianFundamentalEntire z) := by
  refine ((hasSum_gaussianFundamentalEntire z).mul_left (a : ℂ)).congr_fun fun n => ?_
  push_cast; ring

private theorem reverse_radialAxialMul_one' (u v : (Fin 2 → ℝ) → ℝ) (p : ℝ × EuclideanPoint m) :
    CliffordAlgebra.reverse (radialAxialMul m u v (fun _ => 1) p) = radialAxialMul m u v (fun _ => 1) p := by
  simp [radialAxialMul, CliffordAlgebra.reverse_ι]

private theorem realize_one (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (1 : CliffordPolynomial m) x = 1 :=
  cliffordPolynomialRealize_ofClifford_one x

/-- `M` is fixed by the reversion: off the axis it is `Ft[c⁻¹H, 1]`, a scalar plus a vector, and the
axis is in the closure. -/
private theorem reverse_gaussianFundamentalRemainder (hm : Odd m) (p : ℝ × EuclideanPoint m) :
    CliffordAlgebra.reverse (gaussianFundamentalRemainder m p) = gaussianFundamentalRemainder m p := by
  have hm1 : 1 ≤ m := by obtain ⟨M, rfl⟩ := hm; omega
  set a : ℝ := ((-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) ^ 2)⁻¹
  obtain ⟨hmono, -, heq⟩ := fueterTransform_entire hm (k := 0) one_mem_homogeneousMonogenicSubmodule
    (hasSum_scaled a)
  have hoff : ∀ q : ℝ × EuclideanPoint m, q.2 ≠ 0 →
      CliffordAlgebra.reverse (gaussianFundamentalRemainder m q) = gaussianFundamentalRemainder m q := by
    intro q hq
    rw [gaussianFundamentalRemainder, ← heq hq,
      fueterTransform_eqOn hm isOpen_upperHalfPlaneSet (fun z hz => hz)
        ((differentiable_gaussianFundamentalEntire.const_mul (a : ℂ)).differentiableOn)
        one_mem_homogeneousMonogenicSubmodule ((mem_radialAxialDomain_upper (m := m)).2 hq)]
    have : cliffordPolynomialRealize m (1 : CliffordPolynomial m) = fun _ => 1 :=
      funext realize_one
    rw [this]
    exact reverse_radialAxialMul_one' _ _ q
  by_cases hp : p.2 = 0
  swap; · exact hoff p hp
  -- the axis: a limit of points off the axis
  set e : EuclideanPoint m := Pi.single ⟨0, hm1⟩ 1
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h ⟨0, hm1⟩
  set q : ℕ → ℝ × EuclideanPoint m := fun j => (p.1, p.2 + ((j : ℝ) + 1)⁻¹ • e)
  have hq : ∀ j, (q j).2 ≠ 0 := fun j => by
    simp only [q, hp, zero_add]
    exact smul_ne_zero (inv_ne_zero (by positivity)) he
  have hlim : Tendsto q atTop (𝓝 p) := by
    have h0 : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have := (tendsto_const_nhds (x := p.2)).add (h0.smul_const e)
    rw [zero_smul, add_zero] at this
    exact (tendsto_const_nhds (x := p.1)).prodMk_nhds this
  -- continuity of `𝔈 ∘ reverse ∘ M` and `𝔈 ∘ M`
  have hcont : Continuous (ckCoordinates (gaussianFundamentalRemainder m)) := by
    exact continuous_iff_continuousAt.2 fun q => (hmono q (mem_univ q)).1.continuousAt
  let L : EuclideanCliffordCoordinates m →ₗ[ℝ] EuclideanCliffordCoordinates m :=
    (𝔈).toLinearMap ∘ₗ (CliffordAlgebra.reverse (Q := euclideanQuadraticForm m)) ∘ₗ
      (𝔈).symm.toLinearMap
  have hL : Continuous fun q => L (ckCoordinates (gaussianFundamentalRemainder m) q) :=
    (LinearMap.continuous_of_finiteDimensional L).comp hcont
  have h1 := (hL.tendsto p).comp hlim
  have h2 := (hcont.tendsto p).comp hlim
  have hEq : (fun j => L (ckCoordinates (gaussianFundamentalRemainder m) (q j))) =
      fun j => ckCoordinates (gaussianFundamentalRemainder m) (q j) := by
    funext j
    simp only [L, ckCoordinates, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, hoff (q j) (hq j)]
  have := tendsto_nhds_unique (by rw [Function.comp_def] at h1 ⊢; rwa [hEq] at h1) h2
  apply (euclideanCliffordCoordinateEquiv m).injective
  simpa [L, ckCoordinates] using this

/-- **[PS09, Proposition 3], p. 13**: for odd `m` and `x ≠ 0`,
`Ft[exp(z²/2)/z, 1](x) = (−1)^{(m−1)/2} ((m − 1)!!)² (x̄/|x|^{m+1} + M(x))`, with `M` an entire
two-sided monogenic function. -/
theorem fueterTransform_exp_half_sq_div (hm : Odd m) :
    SmoothCKMonogenicOnNhd (gaussianFundamentalRemainder m) univ ∧
      (∀ p, smoothCKRightDirac (gaussianFundamentalRemainder m) p = 0) ∧
      ∀ p : ℝ × EuclideanPoint m, p.2 ≠ 0 →
        fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p =
          ((-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) ^ 2) •
            (ckCauchyKernel m p + gaussianFundamentalRemainder m p) := by
  have hm1 : 1 ≤ m := by obtain ⟨M, rfl⟩ := hm; omega
  set c : ℝ := (-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) ^ 2 with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  obtain ⟨hmono, -, heq⟩ := fueterTransform_entire hm (k := 0) one_mem_homogeneousMonogenicSubmodule
    (hasSum_scaled c⁻¹)
  have hM : SmoothCKMonogenicOnNhd (gaussianFundamentalRemainder m) univ := hmono
  refine ⟨hM, fun p => ?_, fun p hp => ?_⟩
  · have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => gaussianFundamentalRemainder m (p.1, x))
        p.2 := by
      have hc' := ((hM p (mem_univ p)).1.differentiableAt (by simp))
      exact hc'.comp (f := fun x : EuclideanPoint m => ((p.1, x) : ℝ × EuclideanPoint m)) p.2
        ((differentiableAt_const _).prodMk differentiableAt_id)
    rw [smoothCKRightDirac_eq_reverse (reverse_gaussianFundamentalRemainder hm) hd,
      (hM p (mem_univ p)).2, map_zero]
  · have hp' := (mem_radialAxialDomain_upper (m := m)).2 hp
    have hf : (fun z : ℂ => Complex.exp (z ^ 2 / 2) / z) =
        fun z => z⁻¹ + gaussianFundamentalEntire z := funext exp_half_sq_div_eq
    have hinv : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {z : ℂ | 0 < z.im} := fun z hz =>
      (differentiableAt_inv (fun h => by simp [h] at hz)).differentiableWithinAt
    rw [hf, fueterTransform_add hm isOpen_upperHalfPlaneSet (fun z hz => hz) hinv
      differentiable_gaussianFundamentalEntire.differentiableOn
      one_mem_homogeneousMonogenicSubmodule hp', Pi.add_apply, smul_add]
    congr 1
    · rw [fueterTransform_inv hm one_mem_homogeneousMonogenicSubmodule hp,
        realize_one, mul_one, ckCauchyKernel_eq_smul_conj, smul_smul]
      congr 1
      have hN : 0 < ckNormSq p := by
        have := Real.sqrt_pos.1 (sqrt_euclideanNormSq_pos hp)
        unfold ckNormSq; positivity
      have hpow : ckNorm p ^ (m + 1) = ckNormSq p ^ (((m : ℝ) + 1) / 2) := by
        rw [ckNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        push_cast; ring_nf
      simp only [Nat.mul_zero, zero_add, hc]
      rw [hpow, div_eq_mul_inv, ← Real.rpow_neg hN.le, neg_div]
    · rw [gaussianFundamentalRemainder, ← heq hp, fueterTransform_const_smul hm
        isOpen_upperHalfPlaneSet (fun z hz => hz)
        differentiable_gaussianFundamentalEntire.differentiableOn
        one_mem_homogeneousMonogenicSubmodule c⁻¹ hp', Pi.smul_apply, smul_smul, mul_inv_cancel₀ hc0,
        one_smul]

/-! ## The explicit formula -/

theorem holPlaneRe_exp_half_sq_div :
    holPlaneRe (fun z => Complex.exp (z ^ 2 / 2) / z) = fun s =>
      Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
        (s 0 * Real.cos (s 0 * s 1) + s 1 * Real.sin (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2) := by
  funext s
  have h1 : ((planeToC s) ^ 2 / 2).re = (s 0 ^ 2 - s 1 ^ 2) / 2 := by
    simp [planeToC, sq, Complex.div_ofNat_re]
  have h2 : ((planeToC s) ^ 2 / 2).im = s 0 * s 1 := by
    simp [planeToC, sq, Complex.div_ofNat_im]; ring
  simp only [holPlaneRe, Complex.div_re, Complex.exp_re, Complex.exp_im, h1, h2]
  simp [planeToC, Complex.normSq_apply]
  ring

theorem holPlaneIm_exp_half_sq_div :
    holPlaneIm (fun z => Complex.exp (z ^ 2 / 2) / z) = fun s =>
      Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
        (s 0 * Real.sin (s 0 * s 1) - s 1 * Real.cos (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2) := by
  funext s
  have h1 : ((planeToC s) ^ 2 / 2).re = (s 0 ^ 2 - s 1 ^ 2) / 2 := by
    simp [planeToC, sq, Complex.div_ofNat_re]
  have h2 : ((planeToC s) ^ 2 / 2).im = s 0 * s 1 := by
    simp [planeToC, sq, Complex.div_ofNat_im]; ring
  simp only [holPlaneIm, Complex.div_im, Complex.exp_re, Complex.exp_im, h1, h2]
  simp [planeToC, Complex.normSq_apply]
  ring

/-- **[PS09, p. 12]**: off the axis, `Ft[exp(z²/2)/z, 1] = (m − 1)!!
(D_r((m−1)/2){e (x₀ cos(x₀r) + r sin(x₀r))/(x₀² + r²)} + ω D^r((m−1)/2){e (x₀ sin(x₀r) −
r cos(x₀r))/(x₀² + r²)})`, `e = exp((x₀² − r²)/2)`. -/
theorem fueterTransform_exp_half_sq_div_eq (hm : Odd m) {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p =
      radialAxialMul m
        (fun t => ((m - 1)‼ : ℝ) * (invCoordDeriv 1)^[(m - 1) / 2] (fun s =>
          Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
            (s 0 * Real.cos (s 0 * s 1) + s 1 * Real.sin (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2)) t)
        (fun t => ((m - 1)‼ : ℝ) * (derivInvCoord 1)^[(m - 1) / 2] (fun s =>
          Real.exp ((s 0 ^ 2 - s 1 ^ 2) / 2) *
            (s 0 * Real.sin (s 0 * s 1) - s 1 * Real.cos (s 0 * s 1)) / (s 0 ^ 2 + s 1 ^ 2)) t)
        (fun _ => 1) p := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (z ^ 2 / 2) / z) {z : ℂ | 0 < z.im} :=
    fun z hz => (differentiableAt_expHalfSqDiv (fun h => by simp [h] at hz)).differentiableWithinAt
  rw [fueterTransform_eqOn hm isOpen_upperHalfPlaneSet (fun z hz => hz) hdiff
    one_mem_homogeneousMonogenicSubmodule ((mem_radialAxialDomain_upper (m := m)).2 hp),
    holPlaneRe_exp_half_sq_div, holPlaneIm_exp_half_sq_div,
    show cliffordPolynomialRealize m (1 : CliffordPolynomial m) = fun _ => 1 from
      funext realize_one]
  simp only [Nat.mul_zero, zero_add]

/-! ## The estimate -/

private theorem cliffordAbs_omega {x : EuclideanPoint m} (hx : x ≠ 0) :
    cliffordAbs ((√(euclideanNormSq x))⁻¹ • ιₘ x) = 1 := by
  have h := cliffordAbs_ckParavector ((0 : ℝ), x)
  have hp : ckParavector ((0 : ℝ), x) = ιₘ x := by simp [ckParavector]
  rw [hp, ckNorm, ckNormSq] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  rw [cliffordAbs_smul, h, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (sqrt_euclideanNormSq_pos hx).ne']

/-- The coefficients `α`, `β` of `Ft[exp(z²/2)/z, 1] = e (α + ωβ)`, `e = exp((x₀² − r²)/2)`. -/
def gaussianFundamentalAlpha (m : ℕ) (p : ℝ × EuclideanPoint m) : ℝ :=
  ((m - 1)‼ : ℝ) * (∑ ν ∈ range ((m - 1) / 2 + 1), invCoordDerivCoeff ((m - 1) / 2) ν *
      (I ^ ν * iteratedDeriv ν expHalfSqDiv (p.1 + √(euclideanNormSq p.2) * I)).re /
        √(euclideanNormSq p.2) ^ (2 * ((m - 1) / 2) - ν)) /
    Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2)

/-- See `gaussianFundamentalAlpha`. -/
def gaussianFundamentalBeta (m : ℕ) (p : ℝ × EuclideanPoint m) : ℝ :=
  ((m - 1)‼ : ℝ) * (∑ ν ∈ range ((m - 1) / 2 + 1), invCoordDerivCoeff ((m - 1) / 2 + 1) (ν + 1) *
      (I ^ ν * iteratedDeriv ν expHalfSqDiv (p.1 + √(euclideanNormSq p.2) * I)).im /
        √(euclideanNormSq p.2) ^ (2 * ((m - 1) / 2) - ν)) /
    Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2)

private theorem smul_decomp {e : ℝ} (he : e ≠ 0) (A B : ℝ) (y : EuclideanCliffordAlgebra m) :
    A • (1 : EuclideanCliffordAlgebra m) + B • y = e • ((A / e) • 1 + (B / e) • y) := by
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ he, mul_div_cancel₀ _ he]

/-- **[PS09, p. 12]**: off the axis `Ft[exp(z²/2)/z, 1] = exp((x₀² − r²)/2) (α + ωβ)`, `α`, `β`
real. -/
theorem fueterTransform_exp_half_sq_div_eq_smul (hm : Odd m) {p : ℝ × EuclideanPoint m}
    (hp : p.2 ≠ 0) :
    fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p =
      Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2) •
        (gaussianFundamentalAlpha m p • (1 : EuclideanCliffordAlgebra m) +
          gaussianFundamentalBeta m p • ((√(euclideanNormSq p.2))⁻¹ • ιₘ p.2)) := by
  have hdiff : DifferentiableOn ℂ expHalfSqDiv {z : ℂ | 0 < z.im} :=
    fun z hz => (differentiableAt_expHalfSqDiv (fun h => by simp [h] at hz)).differentiableWithinAt
  rw [show (fun z : ℂ => Complex.exp (z ^ 2 / 2) / z) = expHalfSqDiv from rfl,
    fueterTransform_eqOn_sum hm isOpen_upperHalfPlaneSet (fun z hz => hz) hdiff
    one_mem_homogeneousMonogenicSubmodule ((mem_radialAxialDomain_upper (m := m)).2 hp)]
  have he : Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hz : planeToC (radialPlanePoint p.1 √(euclideanNormSq p.2)) =
      (p.1 : ℂ) + (√(euclideanNormSq p.2) : ℂ) * I := by simp [planeToC]
  have h1 : (radialPlanePoint p.1 √(euclideanNormSq p.2)) 1 = √(euclideanNormSq p.2) := by simp
  rw [radialAxialMul, realize_one, mul_one, hz, h1]
  simp only [Nat.mul_zero, zero_add]
  exact smul_decomp he _ _ _

/-- **[PS09, p. 12]**: for `K', R > 0` there is `C` with `|α + ωβ| ≤ C` for `|x₀| ≤ K'`, `r ≥ R`. -/
theorem exists_bound_fueterTransform_exp_half_sq_div {K' R : ℝ} (hK : 0 < K')
    (hR : 0 < R) : ∃ C, ∀ p : ℝ × EuclideanPoint m, |p.1| ≤ K' → R ≤ √(euclideanNormSq p.2) →
      cliffordAbs (gaussianFundamentalAlpha m p • (1 : EuclideanCliffordAlgebra m) +
        gaussianFundamentalBeta m p • ((√(euclideanNormSq p.2))⁻¹ • ιₘ p.2)) ≤ C := by
  set N := (m - 1) / 2
  set L : ℝ := (1 + K') / R + 1
  set C₀ : ℝ := 2 / R * Real.exp (R / 2 + R ^ 2 / 8) with hC₀
  set B : ℕ → ℕ → ℕ → ℝ := fun n j ν =>
    |invCoordDerivCoeff n j| * (ν.factorial * C₀ * (2 * L / R) ^ ν) / R ^ (2 * N - 2 * ν)
  refine ⟨((m - 1)‼ : ℝ) * (∑ ν ∈ range (N + 1), B N ν ν) +
    ((m - 1)‼ : ℝ) * (∑ ν ∈ range (N + 1), B (N + 1) (ν + 1) ν), fun p hx hr => ?_⟩
  set r := √(euclideanNormSq p.2)
  have hr0 : 0 < r := hR.trans_le hr
  have hp : p.2 ≠ 0 := fun h => by simp [r, h, euclideanNormSq] at hr0
  set z : ℂ := p.1 + r * I
  set e := Real.exp ((p.1 ^ 2 - r ^ 2) / 2) with he_def
  have he : 0 < e := Real.exp_pos _
  have hz : ‖z‖ ≤ K' + r := by
    calc ‖z‖ ≤ ‖(p.1 : ℂ)‖ + ‖(r : ℂ) * I‖ := norm_add_le _ _
      _ = |p.1| + r := by simp [abs_of_pos hr0]
      _ ≤ K' + r := by linarith
  have hzR : R ≤ ‖z‖ := by
    have : r ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z
      simpa [z, abs_of_pos hr0] using this
    linarith
  have hre : (z ^ 2).re / 2 = (p.1 ^ 2 - r ^ 2) / 2 := by simp [z, sq]
  -- one term
  have hterm : ∀ (n j ν : ℕ), ν ≤ N → ∀ w : ℂ, ‖w‖ ≤ ‖I ^ ν * iteratedDeriv ν expHalfSqDiv z‖ →
      |invCoordDerivCoeff n j * w.re| / r ^ (2 * N - ν) / e ≤ B n j ν ∧
      |invCoordDerivCoeff n j * w.im| / r ^ (2 * N - ν) / e ≤ B n j ν := by
    intro n j ν hν w hw
    have hD := norm_iteratedDeriv_exp_half_sq_div_le hR hzR ν
    rw [hre] at hD
    rw [← hC₀, ← he_def] at hD
    have hw' : ‖w‖ ≤ ν.factorial * (C₀ * e) * (2 * (1 + ‖z‖) / R) ^ ν := by
      refine hw.trans ?_
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact hD
    have h1z : 1 + ‖z‖ ≤ L * r := by
      have : 1 + K' ≤ (1 + K') / R * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hR]; nlinarith
      simp only [L]; nlinarith
    have hpow : (2 * (1 + ‖z‖) / R) ^ ν ≤ (2 * L / R) ^ ν * r ^ ν := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [div_mul_eq_mul_div, mul_assoc]; gcongr) ν
    have hsplit : r ^ (2 * N - ν) = r ^ ν * r ^ (2 * N - 2 * ν) := by
      rw [← pow_add]; congr 1; omega
    have hRr : R ^ (2 * N - 2 * ν) ≤ r ^ (2 * N - 2 * ν) := pow_le_pow_left₀ hR.le hr _
    have key : ∀ y : ℝ, |y| ≤ ‖w‖ →
        |invCoordDerivCoeff n j * y| / r ^ (2 * N - ν) / e ≤ B n j ν := fun y hy => by
      rw [abs_mul, hsplit]
      have hy' : |y| ≤ ν.factorial * (C₀ * e) * ((2 * L / R) ^ ν * r ^ ν) :=
        hy.trans (hw'.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
      simp only [B]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc |invCoordDerivCoeff n j| * |y| * R ^ (2 * N - 2 * ν)
          ≤ |invCoordDerivCoeff n j| * (ν.factorial * (C₀ * e) * ((2 * L / R) ^ ν * r ^ ν)) *
              r ^ (2 * N - 2 * ν) := by gcongr
        _ = |invCoordDerivCoeff n j| * (ν.factorial * C₀ * (2 * L / R) ^ ν) *
              (r ^ ν * r ^ (2 * N - 2 * ν) * e) := by ring
    exact ⟨key _ ((abs_re_le_norm w)), key _ ((abs_im_le_norm w))⟩
  have hsum : ∀ (n : ℕ) (g : ℂ → ℝ) (sh : ℕ → ℕ) (hsh : ∀ ν ≤ N, |invCoordDerivCoeff n (sh ν) *
          g (I ^ ν * iteratedDeriv ν expHalfSqDiv z)| / r ^ (2 * N - ν) / e ≤ B n (sh ν) ν),
      |((m - 1)‼ : ℝ) * (∑ ν ∈ range (N + 1), invCoordDerivCoeff n (sh ν) *
          g (I ^ ν * iteratedDeriv ν expHalfSqDiv z) / r ^ (2 * N - ν)) / e| ≤
        ((m - 1)‼ : ℝ) * ∑ ν ∈ range (N + 1), B n (sh ν) ν := by
    intro n g sh hsh
    rw [abs_div, abs_mul, abs_of_pos he, Nat.abs_cast, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∑ ν ∈ range (N + 1), invCoordDerivCoeff n (sh ν) *
            g (I ^ ν * iteratedDeriv ν expHalfSqDiv z) / r ^ (2 * N - ν)| / e
        ≤ (∑ ν ∈ range (N + 1), |invCoordDerivCoeff n (sh ν) *
            g (I ^ ν * iteratedDeriv ν expHalfSqDiv z) / r ^ (2 * N - ν)|) / e :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) he.le
      _ = ∑ ν ∈ range (N + 1), |invCoordDerivCoeff n (sh ν) *
            g (I ^ ν * iteratedDeriv ν expHalfSqDiv z)| / r ^ (2 * N - ν) / e := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [abs_div, abs_of_pos (pow_pos hr0 _)]
      _ ≤ ∑ ν ∈ range (N + 1), B n (sh ν) ν :=
          Finset.sum_le_sum fun ν hν => hsh ν (Nat.lt_succ_iff.1 (Finset.mem_range.1 hν))
  have hα := hsum N (fun w => w.re) id (fun ν hν => (hterm N ν ν hν _ le_rfl).1)
  have hβ := hsum (N + 1) (fun w => w.im) (· + 1)
    (fun ν hν => (hterm (N + 1) (ν + 1) ν hν _ le_rfl).2)
  refine (cliffordAbs_add_le _ _).trans ?_
  rw [cliffordAbs_smul, cliffordAbs_smul, cliffordAbs_one, cliffordAbs_omega hp, mul_one, mul_one]
  exact add_le_add hα hβ

/-- **[PS09, Proposition 3], p. 13**: for odd `m` and `K', R > 0` there is `C` with
`|Ft[exp(z²/2)/z, 1](x)| ≤ C exp(−r²/2)` for `|x₀| ≤ K'` and `r ≥ R`. -/
theorem exists_bound_fueterTransform_exp_half_sq_div' (hm : Odd m) {K' R : ℝ} (hK : 0 < K')
    (hR : 0 < R) : ∃ C, ∀ p : ℝ × EuclideanPoint m, |p.1| ≤ K' → R ≤ √(euclideanNormSq p.2) →
      cliffordAbs (fueterTransform m 0 (fun z => Complex.exp (z ^ 2 / 2) / z) 1 p) ≤
        C * Real.exp (-(√(euclideanNormSq p.2)) ^ 2 / 2) := by
  obtain ⟨C, hC⟩ := exists_bound_fueterTransform_exp_half_sq_div (m := m) hK hR
  refine ⟨Real.exp (K' ^ 2 / 2) * C, fun p hx hr => ?_⟩
  have hp : p.2 ≠ 0 := fun h => by
    have : (0 : ℝ) < √(euclideanNormSq p.2) := hR.trans_le hr
    simp [h, euclideanNormSq] at this
  rw [fueterTransform_exp_half_sq_div_eq_smul hm hp, cliffordAbs_smul,
    abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2) ≤
      Real.exp (K' ^ 2 / 2) * Real.exp (-(√(euclideanNormSq p.2)) ^ 2 / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : p.1 ^ 2 ≤ K' ^ 2 := by
      have := abs_le.1 hx
      nlinarith
    nlinarith
  calc Real.exp ((p.1 ^ 2 - √(euclideanNormSq p.2) ^ 2) / 2) * cliffordAbs _
      ≤ Real.exp (K' ^ 2 / 2) * Real.exp (-(√(euclideanNormSq p.2)) ^ 2 / 2) * C :=
        mul_le_mul h1 (hC p hx hr) (cliffordAbs_nonneg _) (by positivity)
    _ = _ := by ring

/-! ## The estimate of the introduction -/

private theorem continuousOn_cliffordAbs_gaussianFundamental (hm : Odd m) :
    ContinuousOn (fun p => cliffordAbs (ckCauchyKernel m p + gaussianFundamentalRemainder m p))
      {p | p ≠ 0} := by
  have hM := (fueterTransform_exp_half_sq_div hm).1
  have hg : Continuous fun c : EuclideanCliffordCoordinates m =>
      ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Finset (Fin m)))‖ :=
    (PiLp.continuous_toLp 2 _).norm
  intro p hp
  have hp' : p ∈ axialDomain m ckKernelDomain := by
    show 0 < p.1 ^ 2 + euclideanNormSq p.2
    rcases eq_or_ne p.2 0 with h | h
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h)
      have := euclideanNormSq_nonneg p.2
      positivity
    · have := Real.sqrt_pos.1 (sqrt_euclideanNormSq_pos h)
      positivity
  have hK := ((smoothCKMonogenicOnNhd_ckCauchyKernel (n := m) p hp').1.continuousAt)
  have hMc := ((hM p (mem_univ p)).1.continuousAt)
  have : (fun p => cliffordAbs (ckCauchyKernel m p + gaussianFundamentalRemainder m p)) =
      (fun c => ‖(WithLp.toLp 2 c : EuclideanSpace ℝ (Finset (Fin m)))‖) ∘
        (ckCoordinates (ckCauchyKernel m) + ckCoordinates (gaussianFundamentalRemainder m)) := by
    funext q; simp [cliffordAbs, ckCoordinates, map_add]
  rw [this]
  exact (hg.continuousAt.comp (hK.add hMc)).continuousWithinAt

/-- **[PS09, p. 2]**: `E(x) = x̄/|x|^{m+1} + M(x)` satisfies `|E(x)| ≤ C exp(−|x|²/2)` for
`|x₀| ≤ K` and `|x| ≥ R`, `K, R > 0`. -/
theorem exists_bound_gaussianFundamental (hm : Odd m) {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    ∃ C, ∀ p : ℝ × EuclideanPoint m, |p.1| ≤ K → R ≤ ckNorm p →
      cliffordAbs (ckCauchyKernel m p + gaussianFundamentalRemainder m p) ≤
        C * Real.exp (-ckNorm p ^ 2 / 2) := by
  obtain ⟨C₁, hC₁⟩ := exists_bound_fueterTransform_exp_half_sq_div' hm hK hR
  set c : ℝ := (-1) ^ ((m - 1) / 2) * ((m - 1)‼ : ℝ) ^ 2 with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  set S : Set (ℝ × EuclideanPoint m) :=
    {p | |p.1| ≤ K ∧ √(euclideanNormSq p.2) ≤ R ∧ R ≤ ckNorm p}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isClosed_le (f := fun p : ℝ × EuclideanPoint m => √(euclideanNormSq p.2)) ?_
          continuous_const).inter
        (isClosed_le (g := fun p : ℝ × EuclideanPoint m => ckNorm p) continuous_const ?_))
      · exact Real.continuous_sqrt.comp (by unfold euclideanNormSq; fun_prop)
      · exact Real.continuous_sqrt.comp continuous_ckNormSq
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × EuclideanPoint m)) (r := K + R)).subset ?_
      rintro p ⟨h1, h2, -⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      refine max_le (by rw [Real.norm_eq_abs]; linarith) ?_
      refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      refine le_trans ?_ (h2.trans (by linarith))
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => p.2 j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have hS0 : S ⊆ {p | p ≠ 0} := by
    rintro p ⟨-, -, h3⟩ h0
    rw [h0] at h3
    simp [ckNorm, ckNormSq, euclideanNormSq] at h3
    linarith
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn
    ((continuousOn_cliffordAbs_gaussianFundamental hm).mono hS0)
  refine ⟨|c|⁻¹ * |C₁| * Real.exp (K ^ 2 / 2) + |B| * Real.exp ((K ^ 2 + R ^ 2) / 2),
    fun p hx hp => ?_⟩
  have hN : ckNorm p ^ 2 = p.1 ^ 2 + √(euclideanNormSq p.2) ^ 2 := by
    rw [ckNorm_sq, ckNormSq, Real.sq_sqrt (euclideanNormSq_nonneg _)]
  have hx2 : p.1 ^ 2 ≤ K ^ 2 := by have := abs_le.1 hx; nlinarith
  have hE0 := cliffordAbs_nonneg (ckCauchyKernel m p + gaussianFundamentalRemainder m p)
  rcases le_or_gt R √(euclideanNormSq p.2) with hr | hr
  · -- off the strip near the axis: Proposition 3
    have hp2 : p.2 ≠ 0 := fun h => by
      have : (0 : ℝ) < √(euclideanNormSq p.2) := hR.trans_le hr
      simp [h, euclideanNormSq] at this
    have h1 := hC₁ p hx hr
    rw [(fueterTransform_exp_half_sq_div hm).2.2 p hp2, cliffordAbs_smul] at h1
    have hcpos : 0 < |c| := abs_pos.2 hc0
    have h2 : cliffordAbs (ckCauchyKernel m p + gaussianFundamentalRemainder m p) ≤
        |c|⁻¹ * |C₁| * Real.exp (-√(euclideanNormSq p.2) ^ 2 / 2) := by
      rw [mul_assoc, le_inv_mul_iff₀ hcpos]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    have h3 : Real.exp (-√(euclideanNormSq p.2) ^ 2 / 2) ≤
        Real.exp (K ^ 2 / 2) * Real.exp (-ckNorm p ^ 2 / 2) := by
      rw [← Real.exp_add, hN]; exact Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ |c|⁻¹ * |C₁| * (Real.exp (K ^ 2 / 2) * Real.exp (-ckNorm p ^ 2 / 2)) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = |c|⁻¹ * |C₁| * Real.exp (K ^ 2 / 2) * Real.exp (-ckNorm p ^ 2 / 2) := by ring
      _ ≤ |c|⁻¹ * |C₁| * Real.exp (K ^ 2 / 2) * Real.exp (-ckNorm p ^ 2 / 2) +
          |B| * Real.exp ((K ^ 2 + R ^ 2) / 2) * Real.exp (-ckNorm p ^ 2 / 2) :=
          le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  · -- near the axis: a compact set avoiding the origin
    have hmem : p ∈ S := ⟨hx, hr.le, hp⟩
    have h1 := hB p hmem
    rw [Real.norm_eq_abs, abs_of_nonneg hE0] at h1
    have h3 : 1 ≤ Real.exp ((K ^ 2 + R ^ 2) / 2) * Real.exp (-ckNorm p ^ 2 / 2) := by
      rw [← Real.exp_add, hN]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_nonneg (euclideanNormSq p.2)])
    calc _ ≤ |B| := h1.trans (le_abs_self B)
      _ ≤ |B| * (Real.exp ((K ^ 2 + R ^ 2) / 2) * Real.exp (-ckNorm p ^ 2 / 2)) :=
          le_mul_of_one_le_right (abs_nonneg B) h3
      _ = |B| * Real.exp ((K ^ 2 + R ^ 2) / 2) * Real.exp (-ckNorm p ^ 2 / 2) := by ring
      _ ≤ |c|⁻¹ * |C₁| * Real.exp (K ^ 2 / 2) * Real.exp (-ckNorm p ^ 2 / 2) +
          |B| * Real.exp ((K ^ 2 + R ^ 2) / 2) * Real.exp (-ckNorm p ^ 2 / 2) :=
          le_add_of_nonneg_left (by positivity)
      _ = _ := by ring

end CliffordAnalysis
