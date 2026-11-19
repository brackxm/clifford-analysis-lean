/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HermiteTransform.HermiteTransformMultiPattern
public import ClassicalAnalysis.HermiteTransform.HermiteTransformPowerSeries
public import ClassicalAnalysis.Gaussian.HermiteGeneratingFunction
public import ClassicalAnalysis.Gaussian.OrnsteinUhlenbeckKernel

/-!
# Generating functions of the higher dimensional Hermite filters and coefficients

The generating functions of [BDeSS03, §3] (pp. 7–8), for a scale `σ > 0`, on `ℝᵐ` with
multi-indices `α : Fin m → ℕ`, `u^α = ∏ⱼ uⱼ^{αⱼ}` (`euclideanMonomial`), `α! = ∏ⱼ αⱼ!`. The source's
operator `∑ⱼ uⱼ ∂/∂(xⱼ/σ)` is `σ` times the derivative in the direction `u`
(`lineDeriv_eq_sum_mul_euclideanPartial`); its `i`-th power is taken as the `i`-th iterated line
derivative. The source's `∑_{i₁} ∑_{k₂ ≤ i₁} ⋯ ∑_{kₘ ≤ k_{m−1}}` over the multi-indices
`(i₁ − k₂, …, kₘ)` of length `i₁` is `∑_{|α| = i}` over `Finset.Nat.antidiagonalTuple m i`.

## Main results

* `hermiteFilterGeneratingTerm_eq`, `hermiteFilterGeneratingTerm_eq_euclideanPartialMulti` —
  `F̃_i(u; x) = (1/i!) (∑ⱼ uⱼ ∂/∂(xⱼ/σ))^i (Ṽ^σ(x))²
    = (1/(√π σ))ᵐ ∑_{|k| = i} u^k/k! ∂^k_{(x/σ)} e^{−|x|²/σ²}
    = 2^{i/2} ∑_{|α| = i} u^α/√α! D_α^σ(x)`;
* `hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm` —
  `D_α^σ(x) = 2^{−|α|/2} (α!)^{−1/2} ∂_u^α F̃_{|α|}(u; x)` at every `u`;
* `hasSum_hermiteFilterGeneratingTerm`, `hasSum_hermiteFilterGenerating` — the generating function
  `F̃(u; x) = ∑_i 2^{−i/2} F̃_i(u; x) = ∑_α u^α/√α! D_α^σ(x)`, in closed form
  `F̃(u; x) = (Ṽ^σ(x + σu/√2))²` (`hermiteFilterGenerating`);
  `hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGenerating` —
  `D_α^σ(x) = (α!)^{−1/2} (∂_u^α F̃(u; x))_{u=0}`;
* `hasSum_hermiteCoefficientGenerating`,
  `hermiteCoefficientMulti_eq_euclideanPartialMulti_hermiteCoefficientGenerating`,
  `hasSum_euclideanPartialMulti_hermiteCoefficientGenerating` — for `L ∈ L²(ℝᵐ)` and
  `L^σ(u; t) = (L ⋆ F̃(u; ·))(t)`: `L_α^σ(t) = (α!)^{−1/2} (∂_u^α L^σ(u; t))_{u=0}` and
  `L^σ(u; t) = ∑_α u^α/α! (∂_u^α L^σ)(0; t) = ∑_α u^α/√α! L_α^σ(t)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Topology

namespace ClassicalAnalysis

/-! ### One variable -/

/-- `aⁿ/√n! ≤ (4a²)ⁿ/n! + (1/4)ⁿ`. -/
theorem pow_div_sqrt_factorial_le {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a ^ n / √(n.factorial : ℝ) ≤ (4 * a ^ 2) ^ n / n.factorial + (1 / 4) ^ n := by
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hs : 0 < √(n.factorial : ℝ) := Real.sqrt_pos.2 hf
  set t := a ^ n / √(n.factorial : ℝ)
  set X := (4 * a ^ 2) ^ n / n.factorial
  set Y : ℝ := (1 / 4) ^ n
  have ht : 0 ≤ t := by positivity
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have htXY : t ^ 2 = X * Y := by
    simp only [t, X, Y]
    rw [div_pow, Real.sq_sqrt hf.le, div_mul_eq_mul_div, ← mul_pow,
      show 4 * a ^ 2 * (1 / 4) = a ^ 2 by ring, ← pow_mul, mul_comm n 2, pow_mul]
  nlinarith [sq_nonneg (X - Y), sq_nonneg (X + Y - 2 * t)]

/-- `∑ₙ aⁿ/√n! < ∞`. -/
theorem summable_pow_div_sqrt_factorial {a : ℝ} (ha : 0 ≤ a) :
    Summable fun n : ℕ => a ^ n / √(n.factorial : ℝ) :=
  Summable.of_nonneg_of_le (fun n => by positivity) (pow_div_sqrt_factorial_le ha)
    ((Real.summable_pow_div_factorial _).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)))

/-- The filter functions are continuous. -/
theorem continuous_hermiteFilter (σ : ℝ) (n : ℕ) : Continuous (hermiteFilter σ n) := by
  unfold hermiteFilter hermiteTransformPoly physHermite
  exact (continuous_const.mul (continuous_const.mul
    ((Polynomial.hermite n).continuous_aeval.comp (by fun_prop)))).mul
    (((continuous_hermiteWindow σ).comp continuous_neg).pow 2)

/-- `√(2ⁿ) = √2ⁿ`. -/
theorem sqrt_two_pow_eq (n : ℕ) : √((2 : ℝ) ^ n) = √2 ^ n := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) n), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt zero_le_two]

/-- `√(2ⁿ n!) = √2ⁿ √n!`. -/
theorem sqrt_two_pow_mul_factorial (n : ℕ) :
    √(2 ^ n * (n.factorial : ℝ)) = √2 ^ n * √(n.factorial : ℝ) := by
  rw [Real.sqrt_mul (by positivity), sqrt_two_pow_eq]

/-- **A Gaussian bound for the filter functions**, from `hₙ(z)² ≤ e √(n + 1) 2ⁿ n!`:
`|D_n^σ(y)| ≤ √e (√π σ)^{−1/2} √2ⁿ Ṽ^σ(y)`. -/
theorem abs_hermiteFilter_le {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (y : ℝ) :
    |hermiteFilter σ n y| ≤
      √(rexp 1) * (√(√π * σ))⁻¹ * √2 ^ n * hermiteWindow σ y := by
  have hs : 0 < √(2 ^ n * (n.factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have he : rexp (-y ^ 2 / σ ^ 2) = rexp (-((y / σ) ^ 2) / 2) * rexp (-((y / σ) ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hD : hermiteFilter σ n y = (-1) ^ n / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) *
      hermiteFunction n (y / σ) * rexp (-((y / σ) ^ 2) / 2) := by
    rw [hermiteFilter_eq hσ, ← physHermite_mul_exp, he]
    ring
  have hV : hermiteWindow σ y = (√(√π * σ))⁻¹ * rexp (-((y / σ) ^ 2) / 2) := by
    rw [hermiteWindow_eq]
  have hh : |hermiteFunction n (y / σ)| ≤ √(rexp 1) * √2 ^ n * √(2 ^ n * (n.factorial : ℝ)) := by
    have h1 := hermiteFunction_sq_le n (y / σ)
    have h2 : √((n : ℝ) + 1) ≤ 2 ^ n := by
      have h3 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      calc √((n : ℝ) + 1) ≤ √((2 ^ n) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 ^ n := Real.sqrt_sq (by positivity)
    have h3 : rexp 1 * √((n : ℝ) + 1) * 2 ^ n * n.factorial ≤
        rexp 1 * 2 ^ n * (2 ^ n * n.factorial) := by
      have : 0 ≤ rexp 1 * 2 ^ n * (n.factorial : ℝ) := by positivity
      nlinarith [Real.exp_pos 1, Real.sqrt_nonneg ((n : ℝ) + 1)]
    refine (Real.abs_le_sqrt (h1.trans h3)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), sqrt_two_pow_eq]
  have hkey : (√(√π * σ))⁻¹ * (√(√π * σ))⁻¹ = 1 / (σ * √π) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), mul_comm, one_div]
  rw [hD, hV, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (σ * √π)),
    abs_of_pos (Real.exp_pos _)]
  calc 1 / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) * |hermiteFunction n (y / σ)| *
        rexp (-((y / σ) ^ 2) / 2)
      ≤ 1 / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) *
          (√(rexp 1) * √2 ^ n * √(2 ^ n * (n.factorial : ℝ))) * rexp (-((y / σ) ^ 2) / 2) := by
        gcongr
    _ = √(rexp 1) * √2 ^ n * ((√(√π * σ))⁻¹ * (√(√π * σ))⁻¹) * rexp (-((y / σ) ^ 2) / 2) := by
        rw [hkey]
        field_simp
    _ = √(rexp 1) * (√(√π * σ))⁻¹ * √2 ^ n * ((√(√π * σ))⁻¹ * rexp (-((y / σ) ^ 2) / 2)) := by
        ring

/-- **The generating function of the one-dimensional filter functions**:
`∑ₙ sⁿ/√n! D_n^σ(y) = (Ṽ^σ(y + σs/√2))²`, from the generating function of the Hermite
functions. -/
theorem hasSum_hermiteFilter_mul_pow {σ : ℝ} (hσ : 0 < σ) (s y : ℝ) :
    HasSum (fun n => s ^ n / √(n.factorial : ℝ) * hermiteFilter σ n y)
      (hermiteWindow σ (y + σ / √2 * s) ^ 2) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  have hs2 : 0 < √2 := by positivity
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have he : rexp (-y ^ 2 / σ ^ 2) = rexp (-((y / σ) ^ 2) / 2) * rexp (-((y / σ) ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have h := (hasSum_hermiteFunction_mul_pow_div_factorial (y / σ) (-s / √2)).mul_left
    (1 / (σ * √π) * rexp (-((y / σ) ^ 2) / 2))
  convert h using 1
  · funext n
    rw [hermiteFilter_eq hσ, he, ← physHermite_mul_exp, sqrt_two_pow_mul_factorial, div_pow,
      neg_div, neg_pow]
    have hA : √(n.factorial : ℝ) ^ 2 = n.factorial := Real.sq_sqrt (by positivity)
    have hA0 : 0 < √(n.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
    generalize √(n.factorial : ℝ) = A at hA hA0 ⊢
    rw [← hA]
    field_simp
    rw [neg_pow (s / √2), div_pow]
    field_simp
    simp only [one_pow, mul_one]
  · rw [hermiteWindow_sq hσ.le, mul_assoc, ← Real.exp_add]
    congr 1
    · field_simp
    · congr 1
      field_simp
      ring

/-- The terms of the one-dimensional generating function are bounded by
`√e (√π σ)^{−1/2} (√2|s|)ⁿ/√n! Ṽ^σ(y)`. -/
theorem abs_pow_div_mul_hermiteFilter_le {σ : ℝ} (hσ : 0 < σ) (s y : ℝ) (n : ℕ) :
    |s ^ n / √(n.factorial : ℝ) * hermiteFilter σ n y| ≤
      √(rexp 1) * (√(√π * σ))⁻¹ * ((√2 * |s|) ^ n / √(n.factorial : ℝ)) * hermiteWindow σ y := by
  rw [abs_mul, abs_div, abs_pow, abs_of_pos (Real.sqrt_pos.2 (by positivity))]
  calc |s| ^ n / √(n.factorial : ℝ) * |hermiteFilter σ n y|
      ≤ |s| ^ n / √(n.factorial : ℝ) *
          (√(rexp 1) * (√(√π * σ))⁻¹ * √2 ^ n * hermiteWindow σ y) :=
        mul_le_mul_of_nonneg_left (abs_hermiteFilter_le hσ n y) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The one-dimensional generating function converges absolutely. -/
theorem summable_norm_pow_div_mul_hermiteFilter {σ : ℝ} (hσ : 0 < σ) (s y : ℝ) :
    Summable fun n => ‖s ^ n / √(n.factorial : ℝ) * hermiteFilter σ n y‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (Real.norm_eq_abs _).trans_le (abs_pow_div_mul_hermiteFilter_le hσ s y n))
    (((summable_pow_div_sqrt_factorial (by positivity : 0 ≤ √2 * |s|)).mul_left _).mul_right _)

/-- `dⁿ/dsⁿ (Ṽ^σ(y + σs/√2))²|_{s=0} = √n! D_n^σ(y)`, by the derivative form of `D_n^σ`. -/
theorem iteratedDeriv_hermiteWindow_sq_comp_zero {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun s => hermiteWindow σ (y + σ / √2 * s) ^ 2) 0 =
      √(n.factorial : ℝ) * hermiteFilter σ n y := by
  set g : ℝ → ℝ := fun t => 1 / (σ * √π) * rexp (-t ^ 2 / σ ^ 2)
  have hg : (fun s => hermiteWindow σ (y + σ / √2 * s) ^ 2) =
      fun s => (fun t => g (y + t)) (σ / √2 * s) := by
    funext s
    simp only [g, hermiteWindow_sq hσ.le]
    rw [mul_comm σ √π]
    ring_nf
  have hc : ContDiff ℝ n (fun t => g (y + t)) := by simp only [g]; fun_prop
  rw [hg, iteratedDeriv_comp_const_mul hc]
  simp only [mul_zero]
  rw [iteratedDeriv_comp_const_add]
  simp only [add_zero]
  rw [
    hermiteFilter_eq_iteratedDeriv hσ]
  change (σ / √2) ^ n * iteratedDeriv n g y =
    √(n.factorial : ℝ) * (σ ^ n / √(2 ^ n * (n.factorial : ℝ)) * iteratedDeriv n g y)
  generalize iteratedDeriv n g y = G
  rw [sqrt_two_pow_mul_factorial, div_pow]
  have hs2 : 0 < √2 := by positivity
  have hA0 : 0 < √(n.factorial : ℝ) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- `2^{i/2} = √2ⁱ`. -/
theorem two_rpow_div_two (i : ℕ) : (2 : ℝ) ^ ((i : ℝ) / 2) = √2 ^ i := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast zero_le_two]
  ring_nf

/-! ### Multi-indices and directional derivatives -/

section Multi

variable {m : ℕ}

/-- **Grouping a sum over multi-indices by length**: `∑_α f(α) = ∑_i ∑_{|α| = i} f(α)`. -/
theorem hasSum_finsetSum_antidiagonalTuple {f : (Fin m → ℕ) → ℝ} {a : ℝ} (hf : HasSum f a) :
    HasSum (fun i => ∑ α ∈ Finset.Nat.antidiagonalTuple m i, f α) a := by
  let e : (Σ i : ℕ, Finset.Nat.antidiagonalTuple m i) ≃ (Fin m → ℕ) :=
    { toFun := fun p => p.2.1
      invFun := fun α => ⟨∑ j, α j, α, Finset.Nat.mem_antidiagonalTuple.2 rfl⟩
      left_inv := fun ⟨i, α, h⟩ => by
        have := Finset.Nat.mem_antidiagonalTuple.1 h
        subst this
        rfl
      right_inv := fun α => rfl }
  have h1 : HasSum (f ∘ e) a := e.hasSum_iff.2 hf
  refine h1.sigma fun i => ?_
  change HasSum (fun c : Finset.Nat.antidiagonalTuple m i => f c.1) _
  simpa [Finset.sum_attach] using
    hasSum_fintype (fun c : Finset.Nat.antidiagonalTuple m i => f c)

/-- `(c u)^α = c^{|α|} u^α`. -/
theorem euclideanMonomial_smul (α : Fin m → ℕ) (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    euclideanMonomial α (c • u) = c ^ (∑ j, α j) * euclideanMonomial α u := by
  simp only [euclideanMonomial, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- `u^0 = 1` on `ℝᵐ`. -/
theorem euclideanMonomial_zero (u : EuclideanSpace ℝ (Fin m)) : euclideanMonomial 0 u = 1 := by
  simp [euclideanMonomial]

/-- **The directional derivative in coordinates**: for `f` differentiable at `x`,
`∂_u f(x) = ∑ⱼ uⱼ ∂f/∂xⱼ (x)`; so `∑ⱼ uⱼ ∂/∂(xⱼ/σ) = σ ∂_u` on differentiable functions. -/
theorem lineDeriv_eq_sum_mul_euclideanPartial {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hf : DifferentiableAt ℝ f x) (u : EuclideanSpace ℝ (Fin m)) :
    lineDeriv ℝ f x u = ∑ j, u j * euclideanPartial j f x := by
  classical
  simp_rw [euclideanPartial, hf.lineDeriv_eq_fderiv]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply]

/-- **The iterated directional derivative is a derivative along the line**:
`∂_uⁱ f(x) = dⁱ/dtⁱ f(x + t u)|_{t=0}`, for every `f`. -/
theorem iterate_lineDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : E)
    (i : ℕ) : ∀ (f : E → ℝ) (x : E),
      (fun g y => lineDeriv ℝ g y u)^[i] f x = iteratedDeriv i (fun t : ℝ => f (x + t • u)) 0 := by
  induction i with
  | zero => intro f x; simp
  | succ i ih =>
    intro f x
    rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ']
    congr 1
    funext t
    unfold lineDeriv
    have : (fun s : ℝ => f (x + t • u + s • u)) = fun s => f (x + (t + s) • u) :=
      funext fun s => by simp only [add_smul, add_assoc]
    rw [this, deriv_comp_const_add (f := fun r => f (x + r • u)), add_zero]

/-! ### The generating function of the filter functions -/

/-- The generating function of the filter functions in closed form,
`F̃(u; x) = (Ṽ^σ(x + σu/√2))²` [BDeSS03, §3]; `hasSum_hermiteFilterGenerating` and
`hasSum_hermiteFilterGeneratingTerm` identify it with the source's series. -/
def hermiteFilterGenerating (σ : ℝ) (u x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hermiteWindowMulti σ (x + (σ / √2) • u) ^ 2

/-- The functions `F̃_i(u; x) = (1/i!) (∑ⱼ uⱼ ∂/∂(xⱼ/σ))^i (Ṽ^σ(x))²` [BDeSS03, §3], read as
`σⁱ/i!` times the `i`-th iterated derivative of `(Ṽ^σ)²` in the direction `u`. -/
def hermiteFilterGeneratingTerm (σ : ℝ) (i : ℕ) (u x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  σ ^ i / i.factorial * (fun g y => lineDeriv ℝ g y u)^[i] (fun y => hermiteWindowMulti σ y ^ 2) x

/-- `F̃(u; x) = ∏ⱼ (Ṽ^σ(xⱼ + σuⱼ/√2))²`. -/
theorem hermiteFilterGenerating_eq_prod (σ : ℝ) (u x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterGenerating σ u x = ∏ j, hermiteWindow σ (x j + σ / √2 * u j) ^ 2 := by
  rw [hermiteFilterGenerating, hermiteWindowMulti_eq_prod, ← Finset.prod_pow]
  simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- `u^α/√α! D_α^σ(x) = ∏ⱼ uⱼ^{αⱼ}/√αⱼ! D_{αⱼ}^σ(xⱼ)`. -/
theorem euclideanMonomial_div_mul_hermiteFilterMulti_eq_prod (σ : ℝ) (α : Fin m → ℕ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α x =
      ∏ j, (u j ^ α j / √((α j).factorial : ℝ) * hermiteFilter σ (α j) (x j)) := by
  rw [euclideanMonomial, hermiteFilterMulti_eq_prod, Real.sqrt_prod _ fun j _ => by positivity,
    ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]

/-- **The generating function of the filter functions** [BDeSS03, §3]:
`F̃(u; x) = ∑_α u^α/√α! D_α^σ(x)`, absolutely, with `F̃(u; x) = (Ṽ^σ(x + σu/√2))²`. -/
theorem hasSum_hermiteFilterGenerating {σ : ℝ} (hσ : 0 < σ) (u x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun α => euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
      hermiteFilterMulti σ α x) (hermiteFilterGenerating σ u x) := by
  simp_rw [euclideanMonomial_div_mul_hermiteFilterMulti_eq_prod, hermiteFilterGenerating_eq_prod]
  exact hasSum_pi_prod (f := fun j n => u j ^ n / √(n.factorial : ℝ) * hermiteFilter σ n (x j))
    (fun j => hasSum_hermiteFilter_mul_pow hσ (u j) (x j))
    fun j => summable_norm_pow_div_mul_hermiteFilter hσ (u j) (x j)

/-- The series `∑_α u^α/√α! D_α^σ(x)` converges absolutely. -/
theorem summable_norm_hermiteFilterGenerating {σ : ℝ} (hσ : 0 < σ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    Summable fun α => ‖euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
      hermiteFilterMulti σ α x‖ := by
  simp_rw [euclideanMonomial_div_mul_hermiteFilterMulti_eq_prod, norm_prod]
  exact (hasSum_pi_prod
    (f := fun j n => ‖u j ^ n / √(n.factorial : ℝ) * hermiteFilter σ n (x j)‖)
    (fun j => (summable_norm_pow_div_mul_hermiteFilter hσ (u j) (x j)).hasSum)
    fun j => by simpa only [norm_norm] using
      summable_norm_pow_div_mul_hermiteFilter hσ (u j) (x j)).summable

/-- **The generating function generates the filter functions** [BDeSS03, §3]:
`D_α^σ(x) = (α!)^{−1/2} (∂_u^α F̃(u; x))_{u=0}`. -/
theorem hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGenerating {σ : ℝ}
    (hσ : 0 < σ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x = 1 / √(∏ j, ((α j).factorial : ℝ)) *
      euclideanPartialMulti α (fun u => hermiteFilterGenerating σ u x) 0 := by
  have h : (fun u => hermiteFilterGenerating σ u x) = fun u =>
      ∏ j, (fun j s => hermiteWindow σ (x j + σ / √2 * s) ^ 2) j (u j) :=
    funext fun u => hermiteFilterGenerating_eq_prod σ u x
  rw [h, euclideanPartialMulti_prod (φ := fun j s => hermiteWindow σ (x j + σ / √2 * s) ^ 2)]
  simp only [PiLp.zero_apply]
  simp_rw [iteratedDeriv_hermiteWindow_sq_comp_zero hσ]
  rw [Finset.prod_mul_distrib, ← Real.sqrt_prod _ fun j _ => by positivity,
    ← hermiteFilterMulti_eq_prod]
  have : 0 < √(∏ j, ((α j).factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
  field_simp

@[deprecated (since := "2026-11-18")]
alias hermiteFilterMulti_eq_euclideanMultiPartial_hermiteFilterGenerating :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGenerating

/-- **The generating functions `F̃_i`** [BDeSS03, §3]:
`F̃_i(u; x) = 2^{i/2} ∑_{|α| = i} u^α/√α! D_α^σ(x)`. -/
theorem hermiteFilterGeneratingTerm_eq {σ : ℝ} (hσ : 0 < σ) (i : ℕ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterGeneratingTerm σ i u x = 2 ^ ((i : ℝ) / 2) *
      ∑ α ∈ Finset.Nat.antidiagonalTuple m i,
        euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α x := by
  set f : (Fin m → ℕ) → ℝ := fun α =>
    euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α x
  set b : ℕ → ℝ := fun i => (√2 / σ) ^ i * ∑ α ∈ Finset.Nat.antidiagonalTuple m i, f α
  have hs2 : 0 < √2 := by positivity
  have hφ : ∀ t : ℝ, HasSum (fun i => b i * t ^ i) (hermiteWindowMulti σ (x + t • u) ^ 2) := by
    intro t
    have h := hasSum_finsetSum_antidiagonalTuple
      (hasSum_hermiteFilterGenerating hσ ((√2 * t / σ) • u) x)
    have hx : x + (σ / √2) • ((√2 * t / σ) • u) = x + t • u := by
      rw [smul_smul]
      congr 2
      field_simp
    rw [hermiteFilterGenerating, hx] at h
    refine h.congr_fun fun i => ?_
    simp only [b, f, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.Nat.mem_antidiagonalTuple] at hα
    rw [euclideanMonomial_smul, hα]
    ring
  have hb : ∀ r : ℝ, 0 ≤ r → Summable fun i => |b i| * r ^ i := by
    intro r hr
    have hg := hasSum_finsetSum_antidiagonalTuple
      (summable_norm_hermiteFilterGenerating hσ ((√2 * r / σ) • u) x).hasSum
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hg.summable
    simp only [b]
    rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ √2 / σ)]
    calc (√2 / σ) ^ i * |∑ α ∈ Finset.Nat.antidiagonalTuple m i, f α| * r ^ i
        ≤ (√2 / σ) ^ i * (∑ α ∈ Finset.Nat.antidiagonalTuple m i, |f α|) * r ^ i := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [Finset.Nat.mem_antidiagonalTuple] at hα
          simp only [f, Real.norm_eq_abs, euclideanMonomial_smul, hα]
          have hc : (0 : ℝ) ≤ (√2 * r / σ) ^ i := by positivity
          rw [show (√2 * r / σ) ^ i * euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
              hermiteFilterMulti σ α x = (√2 * r / σ) ^ i * (euclideanMonomial α u /
                √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α x) by ring,
            abs_mul (_ ^ i), abs_of_nonneg hc]
          simp only [div_pow, mul_pow]
          ring
  have hfun : (fun t : ℝ => hermiteWindowMulti σ (x + t • u) ^ 2) =
      fun t => ∑' i, b i * t ^ i := funext fun t => (hφ t).tsum_eq.symm
  rw [hermiteFilterGeneratingTerm, iterate_lineDeriv_apply, hfun,
    iteratedDeriv_tsum_mul_pow_zero hb, two_rpow_div_two]
  simp only [b, div_pow]
  have : (0 : ℝ) < i.factorial := by positivity
  field_simp

/-- **The generating functions `F̃_i` as derivatives of a Gaussian** [BDeSS03, §3]:
`F̃_i(u; x) = (1/(√π σ))ᵐ ∑_{|k| = i} u^k/k! ∂^k_{(x/σ)} e^{−(x₁² + ⋯ + xₘ²)/σ²}`, with
`∂^k_{(x/σ)} = σ^{|k|} ∂^k_x`. -/
theorem hermiteFilterGeneratingTerm_eq_euclideanPartialMulti {σ : ℝ} (hσ : 0 < σ) (i : ℕ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterGeneratingTerm σ i u x = (1 / (√π * σ)) ^ m *
      ∑ k ∈ Finset.Nat.antidiagonalTuple m i, euclideanMonomial k u /
        (∏ j, ((k j).factorial : ℝ)) *
          (σ ^ i * euclideanPartialMulti k (fun y => rexp (-(∑ j, y j ^ 2) / σ ^ 2)) x) := by
  rw [hermiteFilterGeneratingTerm_eq hσ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.Nat.mem_antidiagonalTuple] at hk
  rw [hermiteFilterMulti_eq_euclideanPartialMulti hσ, hk, two_rpow_div_two,
    Real.sqrt_mul (by positivity), sqrt_two_pow_eq]
  have hA : √(∏ j, ((k j).factorial : ℝ)) ^ 2 = ∏ j, ((k j).factorial : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hA0 : 0 < √(∏ j, ((k j).factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
  generalize √(∏ j, ((k j).factorial : ℝ)) = A at hA hA0 ⊢
  rw [← hA]
  have hs2 : 0 < √2 := by positivity
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

@[deprecated (since := "2026-11-18")]
alias hermiteFilterGeneratingTerm_eq_euclideanMultiPartial :=
  hermiteFilterGeneratingTerm_eq_euclideanPartialMulti

/-- **The generating function is the sum of the `F̃_i`** [BDeSS03, §3]:
`F̃(u; x) = ∑_i 2^{−i/2} F̃_i(u; x)`. -/
theorem hasSum_hermiteFilterGeneratingTerm {σ : ℝ} (hσ : 0 < σ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun i : ℕ => 1 / 2 ^ ((i : ℝ) / 2) * hermiteFilterGeneratingTerm σ i u x)
      (hermiteFilterGenerating σ u x) := by
  refine (hasSum_finsetSum_antidiagonalTuple (hasSum_hermiteFilterGenerating hσ u x)).congr_fun
    fun i => ?_
  rw [hermiteFilterGeneratingTerm_eq hσ]
  have : (0 : ℝ) < 2 ^ ((i : ℝ) / 2) := by positivity
  field_simp

/-- **`D_α^σ` from `F̃_{|α|}`** [BDeSS03, §3]:
`D_α^σ(x) = 2^{−|α|/2} (α!)^{−1/2} ∂_u^α F̃_{|α|}(u; x)` at every `u`, `F̃_{|α|}(·; x)` being a
homogeneous polynomial of degree `|α|`. -/
theorem hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm {σ : ℝ}
    (hσ : 0 < σ) (α : Fin m → ℕ) (x v : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x = 1 / 2 ^ (((∑ j, α j : ℕ) : ℝ) / 2) *
      (1 / √(∏ j, ((α j).factorial : ℝ))) *
        euclideanPartialMulti α (fun u => hermiteFilterGeneratingTerm σ (∑ j, α j) u x) v := by
  classical
  set i := ∑ j, α j with hi
  set c : (Fin m → ℕ) → ℝ := fun β => if ∑ j, β j = i then
    2 ^ ((i : ℝ) / 2) * (hermiteFilterMulti σ β x / √(∏ j, ((β j).factorial : ℝ))) else 0
  have hc0 : ∀ β ∉ Finset.Nat.antidiagonalTuple m i, c β = 0 := fun β hβ => by
    rw [Finset.Nat.mem_antidiagonalTuple] at hβ
    simp only [c, hβ, ite_false]
  have hfun : (fun u => hermiteFilterGeneratingTerm σ i u x) =
      fun u => ∑' β, c β * euclideanMonomial β u := by
    funext u
    rw [hermiteFilterGeneratingTerm_eq hσ, tsum_eq_sum (s := Finset.Nat.antidiagonalTuple m i)
      fun β hβ => by rw [hc0 β hβ, zero_mul], Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [Finset.Nat.mem_antidiagonalTuple] at hβ
    simp only [c, hβ, ite_true]
    ring
  have hc : ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → Summable fun β => |c β| * ∏ i, r i ^ β i :=
    fun r _ => summable_of_ne_finset_zero (s := Finset.Nat.antidiagonalTuple m i)
      fun β hβ => by rw [hc0 β hβ, abs_zero, zero_mul]
  rw [hfun, euclideanPartialMulti_tsum_mul_euclideanMonomial α hc]
  dsimp only
  rw [tsum_eq_single 0 fun β hβ => ?_, euclideanMonomial_zero, mul_one,
    euclideanPowerSeriesMultiShift_zero]
  · simp only [c, ← hi, ite_true]
    have hA0 : 0 < √(∏ j, ((α j).factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hA : √(∏ j, ((α j).factorial : ℝ)) ^ 2 = ∏ j, ((α j).factorial : ℝ) :=
      Real.sq_sqrt (by positivity)
    have h2 : (0 : ℝ) < 2 ^ ((i : ℝ) / 2) := by positivity
    generalize √(∏ j, ((α j).factorial : ℝ)) = A at hA hA0 ⊢
    rw [← hA]
    field_simp
  · rw [euclideanPowerSeriesMultiShift,
      foldr_euclideanPowerSeriesShift_apply α c _ (List.nodup_finRange m)]
    have : c (fun j => if j ∈ List.finRange m then β j + α j else β j) = 0 := by
      refine hc0 _ fun h => hβ ?_
      rw [Finset.Nat.mem_antidiagonalTuple] at h
      simp only [List.mem_finRange, ite_true, Finset.sum_add_distrib, ← hi] at h
      funext j
      have : ∑ j, β j = 0 := by omega
      exact (Finset.sum_eq_zero_iff.1 this) j (Finset.mem_univ j)
    rw [this, mul_zero, zero_mul]

@[deprecated (since := "2026-11-18")]
alias hermiteFilterMulti_eq_euclideanMultiPartial_hermiteFilterGeneratingTerm :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm

end Multi

/-! ### The generating function of the Hermite coefficients -/

section Coefficients

variable {m : ℕ}

/-- The function `L^σ(u; t) = (L ⋆ F̃(u; ·))(t) = ∫ L(x) F̃(u; t − x) dx` [BDeSS03, §3], whose
derivatives in `u` at `0` give the Hermite coefficients. -/
def hermiteCoefficientGenerating (σ : ℝ) (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (u t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, L x * hermiteFilterGenerating σ u (t - x)

/-- The filter functions on `ℝᵐ` are continuous. -/
theorem continuous_hermiteFilterMulti (σ : ℝ) (α : Fin m → ℕ) :
    Continuous (hermiteFilterMulti σ α) := by
  have : hermiteFilterMulti σ α = fun x => ∏ j, hermiteFilter σ (α j) (x j) :=
    funext (hermiteFilterMulti_eq_prod σ α)
  rw [this]
  exact continuous_finsetProd _ fun j _ =>
    (continuous_hermiteFilter σ (α j)).comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- The window is even: `Ṽ^σ(t − x) = Ṽ^σ(x − t)`. -/
theorem hermiteWindowMulti_sub_comm (σ : ℝ) (t x : EuclideanSpace ℝ (Fin m)) :
    hermiteWindowMulti σ (t - x) = hermiteWindowMulti σ (x - t) := by
  rw [← neg_sub, hermiteWindowMulti, hermiteWindowMulti]
  simp only [PiLp.neg_apply, neg_sq]

/-- The window translates `Ṽ^σ(· − t)` are square integrable. -/
theorem memLp_hermiteWindowMulti_sub (σ : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    MemLp (fun x => hermiteWindowMulti σ (x - t)) 2 volume := by
  have h := memLp_hermiteTransformFunctionMulti_sub σ 0 t
  simpa [hermiteTransformFunctionMulti, hermiteTransformPolyMulti, physHermite] using h

/-- The bound `√e (√π σ)^{−1/2} (√2|uⱼ|)ⁿ/√n!` of the one-dimensional generating terms, in product
over the coordinates. -/
def hermiteFilterGeneratingBound (σ : ℝ) (u : EuclideanSpace ℝ (Fin m)) (α : Fin m → ℕ) : ℝ :=
  ∏ j, (√(rexp 1) * (√(√π * σ))⁻¹ * ((√2 * |u j|) ^ α j / √((α j).factorial : ℝ)))

/-- `|u^α/√α! D_α^σ(y)| ≤ B_α(u) Ṽ^σ(y)`. -/
theorem abs_euclideanMonomial_div_mul_hermiteFilterMulti_le {σ : ℝ} (hσ : 0 < σ)
    (u : EuclideanSpace ℝ (Fin m)) (α : Fin m → ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    |euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α y| ≤
      hermiteFilterGeneratingBound σ u α * hermiteWindowMulti σ y := by
  rw [euclideanMonomial_div_mul_hermiteFilterMulti_eq_prod, Finset.abs_prod,
    hermiteWindowMulti_eq_prod, hermiteFilterGeneratingBound, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ =>
    abs_pow_div_mul_hermiteFilter_le hσ (u j) (y j) (α j)

/-- `∑_α B_α(u) < ∞`. -/
theorem summable_hermiteFilterGeneratingBound (σ : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    Summable (hermiteFilterGeneratingBound σ u) := by
  have h : ∀ j, Summable fun n : ℕ =>
      √(rexp 1) * (√(√π * σ))⁻¹ * ((√2 * |u j|) ^ n / √(n.factorial : ℝ)) := fun j =>
    (summable_pow_div_sqrt_factorial (by positivity)).mul_left _
  exact (hasSum_pi_prod (fun j => (h j).hasSum) fun j =>
    (h j).congr fun n => (Real.norm_of_nonneg (by positivity)).symm).summable

/-- `∫ |L(x)| Ṽ^σ(t − x) dx < ∞` for `L ∈ L²(ℝᵐ)`. -/
theorem integrable_abs_mul_hermiteWindowMulti_sub {σ : ℝ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : MemLp L 2 volume) (t : EuclideanSpace ℝ (Fin m)) :
    Integrable fun x => |L x| * hermiteWindowMulti σ (t - x) := by
  simp_rw [hermiteWindowMulti_sub_comm σ t]
  exact hL.abs.integrable_mul (memLp_hermiteWindowMulti_sub σ t)

/-- `u^α/√α! L_α^σ(t) = ∫ L(x) u^α/√α! D_α^σ(t − x) dx`. -/
theorem euclideanMonomial_div_mul_hermiteCoefficientMulti (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin m → ℕ) (u t : EuclideanSpace ℝ (Fin m)) :
    euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteCoefficientMulti σ L α t =
      ∫ x, L x * (euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
        hermiteFilterMulti σ α (t - x)) := by
  rw [hermiteCoefficientMulti_eq_integral_hermiteFilterMulti, ← integral_const_mul]
  congr 1
  funext x
  ring

/-- **The generating function of the Hermite coefficients** [BDeSS03, §3]: for `L ∈ L²(ℝᵐ)`,
`L^σ(u; t) = ∑_α u^α/√α! L_α^σ(t)`, by dominated convergence from
`hasSum_hermiteFilterGenerating`. -/
theorem hasSum_hermiteCoefficientGenerating {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (u t : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun α => euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
      hermiteCoefficientMulti σ L α t) (hermiteCoefficientGenerating σ L u t) := by
  simp_rw [euclideanMonomial_div_mul_hermiteCoefficientMulti]
  have hw := summable_hermiteFilterGeneratingBound σ u
  refine hasSum_integral_of_dominated_convergence
    (bound := fun α x => |L x| * (hermiteFilterGeneratingBound σ u α *
      hermiteWindowMulti σ (t - x)))
    (fun α => hL.aestronglyMeasurable.mul (continuous_const.mul
      ((continuous_hermiteFilterMulti σ α).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (fun α => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) ?_
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_euclideanMonomial_div_mul_hermiteFilterMulti_le hσ u α (t - x)) (abs_nonneg _)
  · exact (hw.mul_right _).mul_left _
  · refine ((integrable_abs_mul_hermiteWindowMulti_sub (σ := σ) hL t).const_mul
      (∑' α, hermiteFilterGeneratingBound σ u α)).congr (ae_of_all _ fun x => ?_)
    simp only
    rw [tsum_mul_left, tsum_mul_right]
    ring
  · exact (hasSum_hermiteFilterGenerating hσ u (t - x)).mul_left (L x)

/-- The coefficients `L_α^σ(t)/√α!` satisfy the convergence condition of an everywhere
convergent power series. -/
theorem summable_abs_hermiteCoefficientMulti_mul {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (t : EuclideanSpace ℝ (Fin m))
    (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    Summable fun β => |hermiteCoefficientMulti σ L β t / √(∏ j, ((β j).factorial : ℝ))| *
      ∏ i, r i ^ β i := by
  set v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 r
  set M := ∫ x, |L x| * hermiteWindowMulti σ (t - x)
  have hint := integrable_abs_mul_hermiteWindowMulti_sub (σ := σ) hL t
  refine Summable.of_nonneg_of_le (fun β => by
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _))
    (fun β => ?_) ((summable_hermiteFilterGeneratingBound σ v).mul_right M)
  have hmono : euclideanMonomial β v = ∏ i, r i ^ β i := rfl
  have hmono0 : 0 ≤ euclideanMonomial β v := by
    rw [hmono]; exact Finset.prod_nonneg fun i _ => pow_nonneg (hr i) _
  calc |hermiteCoefficientMulti σ L β t / √(∏ j, ((β j).factorial : ℝ))| * ∏ i, r i ^ β i
      = |euclideanMonomial β v / √(∏ j, ((β j).factorial : ℝ)) *
          hermiteCoefficientMulti σ L β t| := by
        rw [← hmono, abs_mul, abs_div, abs_div, abs_of_nonneg hmono0]
        ring
    _ = |∫ x, L x * (euclideanMonomial β v / √(∏ j, ((β j).factorial : ℝ)) *
          hermiteFilterMulti σ β (t - x))| := by
        rw [euclideanMonomial_div_mul_hermiteCoefficientMulti]
    _ ≤ ∫ x, |L x| * (hermiteFilterGeneratingBound σ v β * hermiteWindowMulti σ (t - x)) := by
        refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
          (ae_of_all _ fun x => abs_nonneg _) ?_ (ae_of_all _ fun x => ?_))
        · exact (hint.const_mul (hermiteFilterGeneratingBound σ v β)).congr
            (ae_of_all _ fun x => by simp only; ring)
        · simp only
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_euclideanMonomial_div_mul_hermiteFilterMulti_le hσ v β (t - x)) (abs_nonneg _)
    _ = hermiteFilterGeneratingBound σ v β * M := by
        rw [← integral_const_mul]
        congr 1
        funext x
        ring

/-- `L^σ(·; t)` is the everywhere convergent power series `∑_α L_α^σ(t)/√α! u^α`. -/
theorem hermiteCoefficientGenerating_eq_tsum {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (t : EuclideanSpace ℝ (Fin m)) :
    (fun u => hermiteCoefficientGenerating σ L u t) = fun u => ∑' β,
      hermiteCoefficientMulti σ L β t / √(∏ j, ((β j).factorial : ℝ)) *
        euclideanMonomial β u := by
  funext u
  rw [← (hasSum_hermiteCoefficientGenerating hσ hL u t).tsum_eq]
  congr 1
  funext β
  ring

/-- **The Hermite coefficients from their generating function** [BDeSS03, §3]: for
`L ∈ L²(ℝᵐ)`, `L_α^σ(t) = (L ⋆ D_α^σ)(t) = (α!)^{−1/2} (∂_u^α L^σ(u; t))_{u=0}`. -/
theorem hermiteCoefficientMulti_eq_euclideanPartialMulti_hermiteCoefficientGenerating {σ : ℝ}
    (hσ : 0 < σ) {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (α : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    hermiteCoefficientMulti σ L α t = 1 / √(∏ j, ((α j).factorial : ℝ)) *
      euclideanPartialMulti α (fun u => hermiteCoefficientGenerating σ L u t) 0 := by
  rw [hermiteCoefficientGenerating_eq_tsum hσ hL t,
    euclideanPartialMulti_tsum_mul_euclideanMonomial_zero α
      fun r hr => summable_abs_hermiteCoefficientMulti_mul hσ hL t r hr]
  have hA0 : 0 < √(∏ j, ((α j).factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hA : √(∏ j, ((α j).factorial : ℝ)) ^ 2 = ∏ j, ((α j).factorial : ℝ) :=
    Real.sq_sqrt (by positivity)
  generalize √(∏ j, ((α j).factorial : ℝ)) = A at hA hA0 ⊢
  rw [← hA]
  field_simp

@[deprecated (since := "2026-11-18")]
alias hermiteCoefficientMulti_eq_euclideanMultiPartial_hermiteCoefficientGenerating :=
  hermiteCoefficientMulti_eq_euclideanPartialMulti_hermiteCoefficientGenerating

/-- The Taylor terms of `L^σ(·; t)`: `u^α/α! (∂_u^α L^σ)(0; t) = u^α/√α! L_α^σ(t)`. -/
theorem euclideanMonomial_div_mul_euclideanPartialMulti_hermiteCoefficientGenerating {σ : ℝ}
    (hσ : 0 < σ) {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (α : Fin m → ℕ)
    (u t : EuclideanSpace ℝ (Fin m)) :
    euclideanMonomial α u / (∏ j, ((α j).factorial : ℝ)) *
        euclideanPartialMulti α (fun v => hermiteCoefficientGenerating σ L v t) 0 =
      euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) *
        hermiteCoefficientMulti σ L α t := by
  rw [hermiteCoefficientMulti_eq_euclideanPartialMulti_hermiteCoefficientGenerating hσ hL α t]
  have hA0 : 0 < √(∏ j, ((α j).factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hA : √(∏ j, ((α j).factorial : ℝ)) ^ 2 = ∏ j, ((α j).factorial : ℝ) :=
    Real.sq_sqrt (by positivity)
  generalize √(∏ j, ((α j).factorial : ℝ)) = A at hA hA0 ⊢
  rw [← hA]
  field_simp

@[deprecated (since := "2026-11-18")]
alias euclideanMonomial_div_mul_euclideanMultiPartial_hermiteCoefficientGenerating :=
  euclideanMonomial_div_mul_euclideanPartialMulti_hermiteCoefficientGenerating

/-- **The generating function of the Hermite coefficients as a Taylor series** [BDeSS03, §3]:
for `L ∈ L²(ℝᵐ)`, `L̃^σ(u; t) = ∑_α u^α/α! (∂_u^α L^σ)(0; t) = ∑_α u^α/√α! L_α^σ(t)`, both equal to
`L^σ(u; t)`. -/
theorem hasSum_euclideanPartialMulti_hermiteCoefficientGenerating {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (u t : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun α => euclideanMonomial α u / (∏ j, ((α j).factorial : ℝ)) *
        euclideanPartialMulti α (fun v => hermiteCoefficientGenerating σ L v t) 0)
      (hermiteCoefficientGenerating σ L u t) := by
  simp_rw [euclideanMonomial_div_mul_euclideanPartialMulti_hermiteCoefficientGenerating hσ hL]
  exact hasSum_hermiteCoefficientGenerating hσ hL u t

@[deprecated (since := "2026-11-18")]
alias hasSum_euclideanMultiPartial_hermiteCoefficientGenerating :=
  hasSum_euclideanPartialMulti_hermiteCoefficientGenerating

end Coefficients

end ClassicalAnalysis
