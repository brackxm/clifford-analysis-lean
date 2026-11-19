/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HermiteTransform.HermiteTransformBasic
public import ClassicalAnalysis.Gaussian.HarmonicOscillator
public import ClassicalAnalysis.SpecialFunctions.OrthogonalPolynomials

/-!
# The classical one-dimensional Hermite transform

Martens' Hermite transform as [BDeSS03, §2] recalls it, for a scale `σ > 0` and a sampling period
`T > 0`, on the objects of `ClassicalAnalysis/HermiteTransform/HermiteTransformBasic.lean`. The expansions are read
in the real `L²(ℝ)`; "under very general conditions" is read as `Ṽ^σ(· − a) L ∈ L²(ℝ)` for the
local expansion and `L ∈ L²(ℝ)` for the complete signal.

## Main results

* `physHermite_eq_iteratedDeriv`, `physHermite_neg` — Rodrigues' formula
  `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}` and the parity `Hₙ(−x) = (−1)ⁿ Hₙ(x)`;
* `integral_hermiteWindow_sq_mul_hermiteTransformPoly` — `∫ (Ṽ^σ)² G_m^σ G_n^σ = δ_{m,n}`;
* `eval_eq_hermiteTransformPoly_of_orthonormal` — the `G_n^σ` are the only polynomials of degree
  `n` with positive leading coefficient orthonormal for `(Ṽ^σ)²` (`eq_of_orthonormal_of_natDegree`,
  Gram–Schmidt uniqueness for a positive definite form);
* `summable_hermiteWindow_sub`, `hermiteWeight_pos`, `le_hermiteWeight`, `exists_hermiteWeight_le`,
  `hermiteWeight_add_period`, `continuous_hermiteWeight` — the weight function `W̃^σ` converges, is
  positive with the uniform lower bound `(√π σ)^{−1/2} e^{−T²/(8σ²)}`, bounded, `T`-periodic and
  continuous; `hasSum_hermiteWeight_inv_mul`, `eq_hermiteWeight_inv_mul_tsum` — the expansion (1);
* `hermiteTransformBasis` — the translates `K_n^σ(· − a)` form a Hilbert basis of `L²(ℝ)`;
  `hasSum_hermiteCoefficient_smul_hermiteTransformLp` — the decomposition (2) with the
  coefficients (3) (`hermiteCoefficient_eq_inner`); `hasSum_hermiteCoefficient_sq` — Parseval's
  theorem within each window;
* `hermiteFilter_eq`, `hermiteFilter_eq_iteratedDeriv` — the filter functions in closed form and as
  derivatives of a Gaussian; `hermiteCoefficient_eq_integral_hermiteFilter`,
  `hermiteCoefficient_eq_convolution` — the coefficients are the convolution `L ⋆ D_n^σ`;
* `hasSum_hermiteCoefficient_smul_hermitePattern`, `hasSum_hermiteWindow_mul_div_hermiteWeight` —
  the pattern-function expansion `L = ∑_k ∑_n L_n^σ(kT) Q_n^σ(· − kT)` in `L²(ℝ)` for `L ∈ L²(ℝ)`,
  `k` outside and `n` inside, as derived from (1) and (2);
  `hasSum_tsum_hermiteCoefficient_smul_hermitePattern` — the paper's order, `n` outside, for
  signals with `∑_k ‖Ṽ^σ(· − kT) L‖_{L²} < ∞`, by Tannery's theorem, a condition every `L ∈ L²(ℝ)`
  of bounded support meets (`summable_sqrt_integral_of_bounded_support`); multiplication by
  `(W̃^σ)⁻¹` is the bounded operator `hermiteWeightInvL2` of `L²(ℝ)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Polynomial MeasureTheory Filter Topology

namespace ClassicalAnalysis

/-! ### The physicists' Hermite polynomials -/

/-- **Rodrigues' formula** `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}` of the physicists' Hermite
polynomial [BDeSS03, §2]. -/
theorem physHermite_eq_iteratedDeriv (n : ℕ) (x : ℝ) :
    physHermite n x = (-1) ^ n * rexp (x ^ 2) * iteratedDeriv n (fun y => rexp (-y ^ 2)) x := by
  have hf : (fun y : ℝ => rexp (-y ^ 2)) = fun y => (fun u => rexp (-(u ^ 2 / 2))) (√2 * y) := by
    funext y
    congr 1
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hf, congrFun (iteratedDeriv_comp_const_mul (f := fun u : ℝ => rexp (-(u ^ 2 / 2)))
    (by fun_prop) √2) x, iteratedDeriv_eq_iterate, deriv_gaussian_eq_hermite_mul_gaussian]
  have he : rexp (x ^ 2) * rexp (-((√2 * x) ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  unfold physHermite
  linear_combination (-(√2 ^ n * aeval (√2 * x) (hermite n) * ((-1) ^ n * (-1) ^ n))) * he -
    √2 ^ n * aeval (√2 * x) (hermite n) * hs

/-- The `n`-th derivative of `e^{−x²}` is `(−1)ⁿ Hₙ(x) e^{−x²}`. -/
theorem iteratedDeriv_exp_neg_sq (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => rexp (-y ^ 2)) x = (-1) ^ n * physHermite n x * rexp (-x ^ 2) := by
  rw [physHermite_eq_iteratedDeriv]
  have he : rexp (x ^ 2) * rexp (-x ^ 2) = 1 := by rw [← Real.exp_add]; simp
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (-(iteratedDeriv n (fun y => rexp (-y ^ 2)) x *
    (rexp (x ^ 2) * rexp (-x ^ 2)))) * hs - iteratedDeriv n (fun y => rexp (-y ^ 2)) x * he

/-- **Parity** `Hₙ(−x) = (−1)ⁿ Hₙ(x)`. -/
theorem physHermite_neg (n : ℕ) (x : ℝ) : physHermite n (-x) = (-1) ^ n * physHermite n x := by
  have h := iteratedDeriv_comp_neg n (fun y : ℝ => rexp (-y ^ 2)) x
  simp only [neg_sq, smul_eq_mul] at h
  rw [physHermite_eq_iteratedDeriv, physHermite_eq_iteratedDeriv, neg_sq, h]
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination
    (-(rexp (x ^ 2) * iteratedDeriv n (fun y => rexp (-y ^ 2)) (-x) * (-1) ^ n)) * hs

/-! ### Uniqueness of orthonormal polynomial families -/

/-- **Orthonormal polynomial families are unique**: for a symmetric positive definite form `B`
on `ℝ[X]`, two families with `deg pₙ = n`, positive leading coefficients and `B pₘ pₙ = δₘₙ`
coincide (Gram–Schmidt uniqueness). -/
theorem eq_of_orthonormal_of_natDegree {B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ}
    (hsymm : ∀ p q, B p q = B q p) (hpos : ∀ p, p ≠ 0 → 0 < B p p) {p q : ℕ → ℝ[X]}
    (hp : ∀ n, (p n).natDegree = n) (hq : ∀ n, (q n).natDegree = n)
    (hpl : ∀ n, 0 < (p n).leadingCoeff) (hql : ∀ n, 0 < (q n).leadingCoeff)
    (hpo : ∀ m n, B (p m) (p n) = if m = n then 1 else 0)
    (hqo : ∀ m n, B (q m) (q n) = if m = n then 1 else 0) (n : ℕ) : p n = q n := by
  have hright : ∀ (a : ℝ) (r t : ℝ[X]), B r (C a * t) = a * B r t := fun a r t => by
    rw [hsymm, apply_C_mul_left, hsymm]
  -- the monic normalizations
  have hmon : ∀ r : ℕ → ℝ[X], (∀ n, (r n).natDegree = n) → (∀ n, 0 < (r n).leadingCoeff) →
      (∀ m n, B (r m) (r n) = if m = n then 1 else 0) →
      IsMonicOrthogonal B fun n => C (r n).leadingCoeff⁻¹ * r n := by
    intro r hr hrl hro
    refine ⟨fun n => monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (hrl n).ne'),
      fun n => by rw [natDegree_C_mul (inv_ne_zero (hrl n).ne'), hr n], fun m n hmn => ?_⟩
    rw [apply_C_mul_left, hright, hro, ite_eq_right hmn, mul_zero, mul_zero]
  have hφ := hmon p hp hpl hpo
  have hψ := hmon q hq hql hqo
  have hpn : ∀ n, p n = C (p n).leadingCoeff * (C (p n).leadingCoeff⁻¹ * p n) := fun n => by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hpl n).ne', C_1, one_mul]
  -- `pₙ` is orthogonal to the polynomials of lower degree
  have hlow : ∀ r : ℝ[X], r.natDegree < n → B (p n) r = 0 := fun r hr => by
    rw [hsymm, hpn n, hright, hφ.apply_eq_zero_of_natDegree_lt hr, mul_zero]
  set a := B (p n) (q n)
  have hd : p n - C a * q n = 0 := by
    refine hψ.eq_zero_of_forall_apply hpos (n := n) ?_ fun k hk => ?_
    · refine (natDegree_sub_le _ _).trans (max_le (hp n).le ?_)
      exact (natDegree_C_mul_le _ _).trans (hq n).le
    · simp only [map_sub, LinearMap.sub_apply, apply_C_mul_left, hright, hqo]
      rcases hk.lt_or_eq with hk | rfl
      · rw [hlow _ (by rw [hq]; exact hk), ite_eq_right hk.ne', mul_zero, mul_zero, mul_zero,
          sub_zero]
      · simp [a]
  have hpq : p n = C a * q n := sub_eq_zero.1 hd
  have ha2 : a * a = 1 := by
    have h1 := hpo n n
    rw [ite_eq_left rfl, hpq, apply_C_mul_left, hright, hqo, ite_eq_left rfl] at h1
    linarith
  have ha : 0 < a := by
    have h1 := hpl n
    rw [hpq, leadingCoeff_mul, leadingCoeff_C] at h1
    exact pos_of_mul_pos_left h1 (hql n).le
  have ha1 : a = 1 := by nlinarith
  rw [hpq, ha1, C_1, one_mul]

/-! ### Affine changes of variables on the line -/

/-- `x ↦ c x + b`, `c ≠ 0`, is quasi-measure-preserving for Lebesgue measure. -/
theorem quasiMeasurePreserving_mul_add {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ => c * x + b) volume volume :=
  (measurePreserving_add_right volume b).quasiMeasurePreserving.comp
    ⟨(measurable_const_mul c).aemeasurable, by
      rw [Real.map_volume_mul_left hc]; exact Measure.smul_absolutelyContinuous⟩

/-- `f(c x + b)`, `c ≠ 0`, is square integrable with `f`. -/
theorem memLp_comp_mul_add {g : ℝ → ℝ} (hg : MemLp g 2 volume) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    MemLp (fun x => g (c * x + b)) 2 volume := by
  have h1 : MemLp (fun z => g (z + b)) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_add_right volume b)
  have hmp : MeasurePreserving (fun x : ℝ => c * x) volume (ENNReal.ofReal |c⁻¹| • volume) :=
    ⟨measurable_const_mul c, Real.map_volume_mul_left hc⟩
  exact (h1.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp

/-- The substitution `x = σ y + a`, `σ > 0`: `∫ g(x) dx = σ ∫ g(σ y + a) dy`. -/
theorem integral_eq_mul_integral_comp_mul_add {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) (a : ℝ) :
    ∫ x, g x = σ * ∫ y, g (σ * y + a) := by
  rw [Measure.integral_comp_mul_left (fun z => g (z + a)) σ, integral_add_right_eq_self,
    abs_of_pos (inv_pos.2 hσ), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]


/-! ### `L²` lemmas for a general measure -/

section General

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The real `L²` inner product of two classes is `∫ f g`, for any measure. -/
theorem real_inner_toLp_toLp {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

/-- `‖[f]‖ = (∫ f²)^{1/2}` in `L²(μ)`. -/
theorem norm_toLp_eq_sqrt_integral {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = √(∫ x, f x ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, real_inner_toLp_toLp]
  simp only [sq]

/-- **Dominated convergence in `L²(μ)`** along a countably generated filter. -/
theorem tendsto_Lp_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Lp ℝ 2 μ} {G : Lp ℝ 2 μ} {B : X → ℝ}
    (hB : MemLp B 2 μ) (hb : ∀ i, ∀ᵐ x ∂μ, |(F i : X → ℝ) x - G x| ≤ B x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun i => (F i : X → ℝ) x) l (𝓝 (G x))) :
    Tendsto F l (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ i, ‖F i - G‖ ^ 2 = ∫ x, ((F i : X → ℝ) x - G x) ^ 2 ∂μ := fun i => by
    rw [L2_norm_sq_eq_integral (𝕜 := ℝ)]
    refine integral_congr_ae ((Lp.coeFn_sub (F i) G).mono fun x hx => ?_)
    simp only [hx, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  have hI : Tendsto (fun i => ∫ x, ((F i : X → ℝ) x - G x) ^ 2 ∂μ) l (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (fun x => B x ^ 2)
      (Eventually.of_forall fun i =>
        (((Lp.aestronglyMeasurable (F i)).sub (Lp.aestronglyMeasurable G)).pow 2))
      (Eventually.of_forall fun i => (hb i).mono fun x hx => by
        rw [Real.norm_eq_abs, Pi.pow_apply, Pi.sub_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 2) hB.integrable_sq
      (hl.mono fun x hx => by simpa using ((hx.sub_const (G x)).pow 2))
    simpa using this
  have h2 : Tendsto (fun i => ‖F i - G‖ ^ 2) l (𝓝 0) := by simp_rw [hsq]; exact hI
  have h3 := (continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

end General

/-! ### The window, the polynomials `G_n^σ` and the functions `K_n^σ` -/

/-- `Hₙ(y) e^{−y²/2}` is the Hermite function `hₙ(y)`. -/
theorem physHermite_mul_exp (n : ℕ) (y : ℝ) :
    physHermite n y * rexp (-(y ^ 2) / 2) = hermiteFunction n y := rfl

/-- `Ṽ^σ(x) = (√π σ)^{−1/2} e^{−(x/σ)²/2}`. -/
theorem hermiteWindow_eq (σ x : ℝ) :
    hermiteWindow σ x = (√(√π * σ))⁻¹ * rexp (-(x / σ) ^ 2 / 2) := by
  unfold hermiteWindow
  congr 2
  ring

/-- `(Ṽ^σ(x))² = (√π σ)⁻¹ e^{−x²/σ²}`. -/
theorem hermiteWindow_sq {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) :
    hermiteWindow σ x ^ 2 = (√π * σ)⁻¹ * rexp (-x ^ 2 / σ ^ 2) := by
  unfold hermiteWindow
  rw [mul_pow, inv_pow, Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) hσ), sq, ← Real.exp_add]
  congr 2
  ring

/-- The window is positive for `σ > 0`. -/
theorem hermiteWindow_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < hermiteWindow σ x :=
  mul_pos (inv_pos.2 (Real.sqrt_pos.2 (mul_pos (Real.sqrt_pos.2 Real.pi_pos) hσ))) (Real.exp_pos _)

/-- The window is nonnegative. -/
theorem hermiteWindow_nonneg (σ x : ℝ) : 0 ≤ hermiteWindow σ x :=
  mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_pos _).le

/-- The window is bounded by its value `(√π σ)^{−1/2}` at `0`. -/
theorem hermiteWindow_le {σ : ℝ} (x : ℝ) : hermiteWindow σ x ≤ (√(√π * σ))⁻¹ := by
  unfold hermiteWindow
  refine mul_le_of_le_one_right (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg x)) (by positivity)

/-- The window is continuous. -/
theorem continuous_hermiteWindow (σ : ℝ) : Continuous (hermiteWindow σ) := by
  unfold hermiteWindow; fun_prop

/-- `K_n^σ(x) = (√π σ)^{−1/2} (2ⁿ n!)^{−1/2} hₙ(x/σ)`, `hₙ` the Hermite function. -/
theorem hermiteTransformFunction_eq (σ : ℝ) (n : ℕ) (x : ℝ) :
    hermiteTransformFunction σ n x =
      (√(√π * σ))⁻¹ * (√(2 ^ n * (n.factorial : ℝ)))⁻¹ * hermiteFunction n (x / σ) := by
  rw [hermiteTransformFunction, hermiteTransformPoly, hermiteWindow_eq, ← physHermite_mul_exp]
  ring

/-- **The orthonormality of the `K_n^σ`**: `∫ K_m^σ K_n^σ = δ_{mn}`. -/
theorem integral_hermiteTransformFunction_mul {σ : ℝ} (hσ : 0 < σ) (m n : ℕ) :
    ∫ x, hermiteTransformFunction σ m x * hermiteTransformFunction σ n x =
      if m = n then 1 else 0 := by
  simp_rw [hermiteTransformFunction_eq]
  have h := Measure.integral_comp_div (fun y => hermiteFunction m y * hermiteFunction n y) σ
  rw [show (fun x => (√(√π * σ))⁻¹ * (√(2 ^ m * (m.factorial : ℝ)))⁻¹ * hermiteFunction m (x / σ) *
      ((√(√π * σ))⁻¹ * (√(2 ^ n * (n.factorial : ℝ)))⁻¹ * hermiteFunction n (x / σ))) =
      fun x => ((√(√π * σ))⁻¹ * (√(2 ^ m * (m.factorial : ℝ)))⁻¹ * ((√(√π * σ))⁻¹ *
        (√(2 ^ n * (n.factorial : ℝ)))⁻¹)) * (hermiteFunction m (x / σ) * hermiteFunction n (x / σ))
      from funext fun x => by ring, integral_const_mul, h, integral_hermiteFunction_mul,
    abs_of_pos hσ, smul_eq_mul]
  split_ifs with hmn
  · subst hmn
    have h1 : √(√π * σ) ^ 2 = √π * σ := Real.sq_sqrt (by positivity)
    have h2 : √(2 ^ m * (m.factorial : ℝ)) ^ 2 = 2 ^ m * m.factorial := Real.sq_sqrt (by positivity)
    have h3 : 0 < √(√π * σ) := Real.sqrt_pos.2 (by positivity)
    have h4 : 0 < √(2 ^ m * (m.factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have h5 : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    field_simp
    rw [h1, h2]
    ring
  · simp

/-- **The orthonormality of the `G_n^σ`** for the weight `(Ṽ^σ)²` [BDeSS03, §2]:
`∫ (Ṽ^σ(x))² G_m^σ(x) G_n^σ(x) dx = δ_{m,n}`. -/
theorem integral_hermiteWindow_sq_mul_hermiteTransformPoly {σ : ℝ} (hσ : 0 < σ) (m n : ℕ) :
    ∫ x, hermiteWindow σ x ^ 2 * hermiteTransformPoly σ m x * hermiteTransformPoly σ n x =
      if m = n then 1 else 0 := by
  rw [← integral_hermiteTransformFunction_mul hσ m n]
  congr 1
  funext x
  simp only [hermiteTransformFunction]
  ring

/-- The translates `x ↦ K_n^σ(x − a)` are square integrable. -/
theorem memLp_hermiteTransformFunction_sub (σ : ℝ) (n : ℕ) (a : ℝ) :
    MemLp (fun x => hermiteTransformFunction σ n (x - a)) 2 volume := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp only [hermiteTransformFunction, hermiteWindow, mul_zero, Real.sqrt_zero, inv_zero,
      zero_mul]
    exact MemLp.zero
  simp_rw [hermiteTransformFunction_eq]
  refine MemLp.const_mul ?_ _
  have e : (fun x => hermiteFunction n ((x - a) / σ)) =
      fun x => hermiteFunction n (σ⁻¹ * x + -(σ⁻¹ * a)) := funext fun x => by congr 1; ring
  rw [e]
  exact memLp_comp_mul_add (memLp_hermiteFunction n) (inv_ne_zero hσ) _

/-- The class in `L²(ℝ)` of the translate `x ↦ K_n^σ(x − a)`. -/
def hermiteTransformLp (σ : ℝ) (n : ℕ) (a : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_hermiteTransformFunction_sub σ n a).toLp _

/-- **The translates `K_n^σ(· − a)` are orthonormal** in `L²(ℝ)`. -/
theorem orthonormal_hermiteTransformLp {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    Orthonormal ℝ fun n => hermiteTransformLp σ n a := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [hermiteTransformLp, hermiteTransformLp, real_inner_toLp_toLp,
    integral_sub_right_eq_self (fun x => hermiteTransformFunction σ m x *
      hermiteTransformFunction σ n x), integral_hermiteTransformFunction_mul hσ]

/-- The inner product with `K_n^σ(· − a)` is `∫ K_n^σ(x − a) F(x) dx`. -/
theorem inner_hermiteTransformLp (σ : ℝ) (n : ℕ) (a : ℝ) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    inner ℝ (hermiteTransformLp σ n a) F = ∫ x, hermiteTransformFunction σ n (x - a) * F x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_hermiteTransformFunction_sub σ n a).coeFn_toLp] with y h1
  change inner ℝ (((memLp_hermiteTransformFunction_sub σ n a).toLp _ : ℝ → ℝ) y) (F y) = _
  rw [h1, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

/-- **Completeness of the translates `K_n^σ(· − a)`**: an `F ∈ L²(ℝ)` orthogonal to all of them
vanishes, by the substitution `x = σ y + a` and the completeness of the Hermite functions. -/
theorem eq_zero_of_inner_hermiteTransformLp {σ : ℝ} (hσ : 0 < σ) (a : ℝ)
    {F : Lp ℝ 2 (volume : Measure ℝ)} (h : ∀ n, inner ℝ (hermiteTransformLp σ n a) F = 0) :
    F = 0 := by
  have hG := memLp_comp_mul_add (Lp.memLp F) hσ.ne' a
  have hc : ∀ n : ℕ, σ * ((√(√π * σ))⁻¹ * (√(2 ^ n * (n.factorial : ℝ)))⁻¹) ≠ 0 := fun n => by
    have : 0 < √(√π * σ) := Real.sqrt_pos.2 (by positivity)
    have : 0 < √(2 ^ n * (n.factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
    positivity
  have h0 : hG.toLp _ = 0 := eq_zero_of_inner_hermiteLpR fun n => by
    have hn := h n
    rw [inner_hermiteTransformLp, integral_eq_mul_integral_comp_mul_add hσ _ a] at hn
    simp_rw [hermiteTransformFunction_eq, add_sub_cancel_right,
      mul_div_cancel_left₀ _ hσ.ne', mul_assoc, integral_const_mul] at hn
    rw [inner_hermiteLpR_toLp]
    rw [← mul_assoc, ← mul_assoc] at hn
    exact (mul_eq_zero.1 hn).resolve_left (by simpa [mul_assoc] using hc n)
  have hae : (fun y => (F : ℝ → ℝ) (σ * y + a)) =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [hG.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y h1 h2
    rw [← h1, h0, h2]
  have hq := (quasiMeasurePreserving_mul_add (inv_ne_zero hσ.ne') (-(σ⁻¹ * a))).ae_eq_comp hae
  refine Lp.ext ?_
  filter_upwards [hq, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x h1 h2
  rw [h2]
  simp only [Function.comp_apply, Pi.zero_apply] at h1 ⊢
  rwa [show σ * (σ⁻¹ * x + -(σ⁻¹ * a)) + a = x by field_simp; ring] at h1

/-- **The Hilbert basis `(K_n^σ(· − a))_n` of `L²(ℝ)`** [BDeSS03, §2]: the window at `a` is
expanded in it. -/
def hermiteTransformBasis {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_hermiteTransformLp hσ a) <| by
    rw [Submodule.eq_bot_iff]
    intro F hF
    exact eq_zero_of_inner_hermiteTransformLp hσ a fun n => Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self n)) hF

/-- The vectors of `hermiteTransformBasis` are the classes of the `K_n^σ(· − a)`. -/
theorem coe_hermiteTransformBasis {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ⇑(hermiteTransformBasis hσ a) = fun n => hermiteTransformLp σ n a :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### The local expansion (2)–(3) and Parseval's theorem -/

/-- **The Hermite coefficient is an inner product** [BDeSS03, (3)]:
`L_n^σ(a) = ⟨K_n^σ(· − a), Ṽ^σ(· − a) L⟩` in `L²(ℝ)`. -/
theorem hermiteCoefficient_eq_inner (σ : ℝ) {L : ℝ → ℝ} (n : ℕ) {a : ℝ}
    (hL : MemLp (fun x => hermiteWindow σ (x - a) * L x) 2 volume) :
    hermiteCoefficient σ L n a = inner ℝ (hermiteTransformLp σ n a) (hL.toLp _) := by
  rw [hermiteTransformLp, real_inner_toLp_toLp, hermiteCoefficient]
  congr 1
  funext x
  simp only [hermiteTransformFunction]
  ring

/-- **The decomposition (2) of the localized signal** [BDeSS03, (2)–(3)], in `L²(ℝ)`: for
`Ṽ^σ(· − a) L ∈ L²(ℝ)`, `Ṽ^σ(x − a) L(x) = ∑ₙ L_n^σ(a) K_n^σ(x − a)`. -/
theorem hasSum_hermiteCoefficient_smul_hermiteTransformLp {σ : ℝ} (hσ : 0 < σ) {L : ℝ → ℝ}
    {a : ℝ} (hL : MemLp (fun x => hermiteWindow σ (x - a) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n a • hermiteTransformLp σ n a) (hL.toLp _) := by
  have h := (hermiteTransformBasis hσ a).hasSum_repr (hL.toLp _)
  simp only [HilbertBasis.repr_apply_apply, coe_hermiteTransformBasis] at h
  simpa only [hermiteCoefficient_eq_inner σ _ hL] using h

/-- **Parseval's theorem within each window** [BDeSS03, §2]:
`∫ L²(x) (Ṽ^σ(x − a))² dx = ∑ₙ (L_n^σ(a))²` for `Ṽ^σ(· − a) L ∈ L²(ℝ)`. -/
theorem hasSum_hermiteCoefficient_sq {σ : ℝ} (hσ : 0 < σ) {L : ℝ → ℝ} {a : ℝ}
    (hL : MemLp (fun x => hermiteWindow σ (x - a) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n a ^ 2)
      (∫ x, L x ^ 2 * hermiteWindow σ (x - a) ^ 2) := by
  have h := (hermiteTransformBasis hσ a).hasSum_inner_mul_inner (hL.toLp _) (hL.toLp _)
  simp only [coe_hermiteTransformBasis, real_inner_toLp_toLp] at h
  convert h using 1
  · funext n
    rw [hermiteCoefficient_eq_inner σ n hL, real_inner_comm (hL.toLp _), sq]
  · congr 1; funext x; ring

/-! ### The filter functions -/

/-- **The filter functions in closed form** [BDeSS03, §2]:
`D_n^σ(x) = (−1)ⁿ (2ⁿ n!)^{−1/2} (σ√π)⁻¹ Hₙ(x/σ) e^{−x²/σ²}`. -/
theorem hermiteFilter_eq {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = (-1) ^ n / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) *
      physHermite n (x / σ) * rexp (-x ^ 2 / σ ^ 2) := by
  rw [hermiteFilter, hermiteTransformPoly, hermiteWindow_sq hσ.le, neg_div, physHermite_neg, neg_sq]
  ring

/-- **The filter functions are derivatives of a Gaussian** [BDeSS03, §2]:
`D_n^σ(x) = σⁿ (2ⁿ n!)^{−1/2} dⁿ/dxⁿ ((σ√π)⁻¹ e^{−x²/σ²})`. -/
theorem hermiteFilter_eq_iteratedDeriv {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) *
      iteratedDeriv n (fun y => 1 / (σ * √π) * rexp (-y ^ 2 / σ ^ 2)) x := by
  rw [iteratedDeriv_const_mul_field]
  have hf : (fun y : ℝ => rexp (-y ^ 2 / σ ^ 2)) = fun y => (fun u => rexp (-u ^ 2)) (σ⁻¹ * y) :=
    funext fun y => by simp only; congr 1; ring
  rw [hf, congrFun (iteratedDeriv_comp_const_mul (f := fun u : ℝ => rexp (-u ^ 2))
    (by fun_prop) σ⁻¹) x, iteratedDeriv_exp_neg_sq, hermiteFilter_eq hσ]
  have h1 : σ ^ n * σ⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hσ.ne', one_pow]
  rw [show σ⁻¹ * x = x / σ by ring, show -(x / σ) ^ 2 = -x ^ 2 / σ ^ 2 by ring]
  linear_combination (-((-1) ^ n / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) *
    physHermite n (x / σ) * rexp (-x ^ 2 / σ ^ 2))) * h1

/-- **The Hermite coefficients are a convolution with the filter function** [BDeSS03, §2]:
`L_n^σ(t) = ∫ L(x) D_n^σ(t − x) dx`, sampled at `t = kT`. -/
theorem hermiteCoefficient_eq_integral_hermiteFilter (σ : ℝ) (L : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    hermiteCoefficient σ L n t = ∫ x, L x * hermiteFilter σ n (t - x) := by
  rw [hermiteCoefficient]
  congr 1
  funext x
  rw [hermiteFilter, neg_sub]
  ring

/-- `L_n^σ = L ⋆ D_n^σ` as mathlib's `convolution`. -/
theorem hermiteCoefficient_eq_convolution (σ : ℝ) (L : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    hermiteCoefficient σ L n t =
      convolution L (hermiteFilter σ n) (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  rw [hermiteCoefficient_eq_integral_hermiteFilter, convolution_def]
  rfl

/-! ### The weight function -/

/-- The Gaussian bound `Ṽ^σ(y) ≤ (√π σ)^{−1/2} e^{σ²/2} e^{−|y|}`. -/
theorem hermiteWindow_le_exp_neg_abs {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    hermiteWindow σ y ≤ (√(√π * σ))⁻¹ * rexp (σ ^ 2 / 2) * rexp (-|y|) := by
  rw [hermiteWindow, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * σ ^ 2)]
  nlinarith [sq_nonneg (|y| - σ ^ 2), sq_abs y, sq_nonneg σ]

/-- `∑_{k ∈ ℤ} e^{−T|k|} < ∞` for `T > 0`. -/
theorem summable_exp_neg_mul_abs_int {T : ℝ} (hT : 0 < T) :
    Summable fun k : ℤ => rexp (-(T * |(k : ℝ)|)) := by
  have hg : Summable fun n : ℕ => rexp (-T) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hT))
  refine Summable.of_nat_of_neg ?_ ?_ <;>
  · refine hg.congr fun n => ?_
    simp only [Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast]
    rw [← Real.exp_nat_mul]
    ring_nf

/-- The window translates are bounded by `C e^{|x|} e^{−T|k|}`. -/
theorem hermiteWindow_sub_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) (k : ℤ) :
    hermiteWindow σ (x - k * T) ≤
      (√(√π * σ))⁻¹ * rexp (σ ^ 2 / 2) * rexp |x| * rexp (-(T * |(k : ℝ)|)) := by
  refine (hermiteWindow_le_exp_neg_abs hσ _).trans ?_
  rw [mul_assoc _ (rexp |x|), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 : |(k : ℝ) * T| = T * |(k : ℝ)| := by rw [abs_mul, abs_of_pos hT, mul_comm]
  have h2 := abs_sub_abs_le_abs_sub ((k : ℝ) * T) x
  rw [abs_sub_comm ((k : ℝ) * T)] at h2
  linarith

/-- **The window translates are summable**: `∑_{k ∈ ℤ} Ṽ^σ(x − kT) < ∞`. -/
theorem summable_hermiteWindow_sub {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    Summable fun k : ℤ => hermiteWindow σ (x - k * T) :=
  Summable.of_nonneg_of_le (fun _ => (hermiteWindow_pos hσ _).le)
    (hermiteWindow_sub_le hσ hT x) ((summable_exp_neg_mul_abs_int hT).mul_left _)

/-- `∑_{k ∈ ℤ} Ṽ^σ(x − kT) = W̃^σ(x)`. -/
theorem hasSum_hermiteWeight {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    HasSum (fun k : ℤ => hermiteWindow σ (x - k * T)) (hermiteWeight σ T x) :=
  (summable_hermiteWindow_sub hσ hT x).hasSum

/-- **`W̃^σ` is `T`-periodic** under integer shifts: `W̃^σ(x − jT) = W̃^σ(x)`. -/
theorem hermiteWeight_sub_int_mul (σ T x : ℝ) (j : ℤ) :
    hermiteWeight σ T (x - j * T) = hermiteWeight σ T x := by
  rw [hermiteWeight, hermiteWeight,
    ← (Equiv.addLeft j).tsum_eq (fun k : ℤ => hermiteWindow σ (x - k * T))]
  congr 1
  funext k
  simp only [Equiv.coe_addLeft, Int.cast_add]
  ring_nf

/-- **`W̃^σ` is `T`-periodic** [BDeSS03, §2]. -/
theorem hermiteWeight_add_period (σ T x : ℝ) : hermiteWeight σ T (x + T) = hermiteWeight σ T x := by
  have h := hermiteWeight_sub_int_mul σ T (x + T) 1
  simp only [Int.cast_one, one_mul, add_sub_cancel_right] at h
  exact h.symm

/-- **A uniform positive lower bound** `W̃^σ(x) ≥ (√π σ)^{−1/2} e^{−T²/(8σ²)}`, from the window
nearest to `x`. -/
theorem le_hermiteWeight {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    (√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2)) ≤ hermiteWeight σ T x := by
  set k₀ := round (x / T)
  have hk : |x - k₀ * T| ≤ T / 2 := by
    have h := abs_sub_round (x / T)
    have : x - k₀ * T = T * (x / T - k₀) := by field_simp
    rw [this, abs_mul, abs_of_pos hT]
    nlinarith
  refine le_trans ?_ ((summable_hermiteWindow_sub hσ hT x).le_tsum k₀
    fun j _ => (hermiteWindow_pos hσ _).le)
  rw [hermiteWindow]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (x - k₀ * T) ^ 2 ≤ (T / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  nlinarith [sq_nonneg σ]

/-- **The weight function is positive** [BDeSS03, §2]. -/
theorem hermiteWeight_pos {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) : 0 < hermiteWeight σ T x :=
  lt_of_lt_of_le (by positivity) (le_hermiteWeight hσ hT x)

/-- **The weight function is bounded**. -/
theorem exists_hermiteWeight_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ∃ C, ∀ x, hermiteWeight σ T x ≤ C := by
  refine ⟨(√(√π * σ))⁻¹ * rexp (σ ^ 2 / 2) * rexp (T / 2) * ∑' k : ℤ, rexp (-(T * |(k : ℝ)|)),
    fun x => ?_⟩
  set k₀ := round (x / T)
  have hk : |x - k₀ * T| ≤ T / 2 := by
    have h := abs_sub_round (x / T)
    have : x - k₀ * T = T * (x / T - k₀) := by field_simp
    rw [this, abs_mul, abs_of_pos hT]
    nlinarith
  rw [← hermiteWeight_sub_int_mul σ T x k₀, hermiteWeight, ← tsum_mul_left]
  refine (summable_hermiteWindow_sub hσ hT _).tsum_le_tsum (fun k => ?_)
    ((summable_exp_neg_mul_abs_int hT).mul_left _)
  refine (hermiteWindow_sub_le hσ hT _ k).trans ?_
  gcongr

/-- **The weight function is continuous**, by the Weierstrass test on `|x − x₀| < 1`. -/
theorem continuous_hermiteWeight {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Continuous (hermiteWeight σ T) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have h : ContinuousOn (hermiteWeight σ T) (Set.Ioo (x₀ - 1) (x₀ + 1)) := by
    refine continuousOn_tsum (fun k => ((continuous_hermiteWindow σ).comp
      (continuous_id.sub continuous_const)).continuousOn)
      ((summable_exp_neg_mul_abs_int hT).mul_left
        ((√(√π * σ))⁻¹ * rexp (σ ^ 2 / 2) * rexp (|x₀| + 1))) fun k x hx => ?_
    rw [Real.norm_of_nonneg (hermiteWindow_pos hσ _).le]
    refine (hermiteWindow_sub_le hσ hT x k).trans ?_
    have : |x| ≤ |x₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x x₀
      have : |x - x₀| < 1 := abs_sub_lt_iff.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
      linarith
    gcongr
  exact h.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

/-- **The expansion (1)** [BDeSS03, (1)], as a sum:
`∑_{k ∈ ℤ} (W̃^σ(x))⁻¹ L(x) Ṽ^σ(x − kT) = L(x)`. -/
theorem hasSum_hermiteWeight_inv_mul {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (x : ℝ) :
    HasSum (fun k : ℤ => (hermiteWeight σ T x)⁻¹ * (L x * hermiteWindow σ (x - k * T))) (L x) := by
  have h := ((hasSum_hermiteWeight hσ hT x).mul_left (L x)).mul_left (hermiteWeight σ T x)⁻¹
  rwa [mul_left_comm, inv_mul_cancel₀ (hermiteWeight_pos hσ hT x).ne', mul_one] at h

/-- **The expansion (1)** [BDeSS03, (1)]:
`L(x) = (W̃^σ(x))⁻¹ ∑_{k ∈ ℤ} L(x) Ṽ^σ(x − kT)`. -/
theorem eq_hermiteWeight_inv_mul_tsum {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (x : ℝ) :
    L x = (hermiteWeight σ T x)⁻¹ * ∑' k : ℤ, L x * hermiteWindow σ (x - k * T) := by
  rw [← tsum_mul_left]
  exact (hasSum_hermiteWeight_inv_mul hσ hT L x).tsum_eq.symm

/-! ### The pattern functions and the expansion of the complete signal -/

/-- `(W̃^σ)⁻¹ ≤ (√π σ)^{1/2} e^{T²/(8σ²)}`. -/
theorem hermiteWeight_inv_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    (hermiteWeight σ T x)⁻¹ ≤ ((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2)))⁻¹ :=
  inv_anti₀ (by positivity) (le_hermiteWeight hσ hT x)

/-- `Ṽ^σ(· − a) L ∈ L²(ℝ)` for `L ∈ L²(ℝ)`. -/
theorem memLp_hermiteWindow_sub_mul (σ : ℝ) {L : ℝ → ℝ} (hL : MemLp L 2 volume) (a : ℝ) :
    MemLp (fun x => hermiteWindow σ (x - a) * L x) 2 volume :=
  hL.of_le_mul (c := (√(√π * σ))⁻¹)
    (((continuous_hermiteWindow σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hL.aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (hermiteWindow_nonneg σ _)]
        exact hermiteWindow_le _)

/-- `g / W̃^σ ∈ L²(ℝ)` for `g ∈ L²(ℝ)`. -/
theorem memLp_div_hermiteWeight {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {g : ℝ → ℝ}
    (hg : MemLp g 2 volume) : MemLp (fun x => g x / hermiteWeight σ T x) 2 volume :=
  hg.of_le_mul (c := ((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2)))⁻¹)
    (hg.aestronglyMeasurable.div₀ (continuous_hermiteWeight hσ hT).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (hermiteWeight_pos hσ hT x),
        div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (hermiteWeight_inv_le hσ hT x) (abs_nonneg _))

/-- `x ↦ Q_n^σ(x − a)` is square integrable. -/
theorem memLp_hermitePattern_sub {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (n : ℕ) (a : ℝ) :
    MemLp (fun x => hermitePattern σ T n (x - a)) 2 volume := by
  have h := memLp_hermiteTransformFunction_sub σ n a
  refine h.of_le_mul (c := ((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2)))⁻¹)
    (h.aestronglyMeasurable.div₀
      ((continuous_hermiteWeight hσ hT).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [hermitePattern]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (hermiteWeight_pos hσ hT (x - a)),
    div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (hermiteWeight_inv_le hσ hT _) (abs_nonneg _)

/-- `(W̃^σ)⁻¹ ∈ L^∞(ℝ)`. -/
theorem memLp_top_hermiteWeight_inv {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    MemLp (fun x => (hermiteWeight σ T x)⁻¹) ⊤ volume :=
  memLp_top_of_bound
    ((continuous_hermiteWeight hσ hT).inv₀
      fun x => (hermiteWeight_pos hσ hT x).ne').aestronglyMeasurable
    (((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2)))⁻¹) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (hermiteWeight_pos hσ hT x).le)]
      exact hermiteWeight_inv_le hσ hT x)

/-- Multiplication by `(W̃^σ)⁻¹`, a bounded operator on `L²(ℝ)`. -/
def hermiteWeightInvL2 {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume ⊤ 2 2 ((memLp_top_hermiteWeight_inv hσ hT).toLp _)

/-- `(W̃^σ)⁻¹ [g] = [g / W̃^σ]`. -/
theorem hermiteWeightInvL2_toLp {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) {g : ℝ → ℝ}
    (hg : MemLp g 2 volume) :
    hermiteWeightInvL2 hσ hT (hg.toLp g) = (memLp_div_hermiteWeight hσ hT hg).toLp _ := by
  refine Lp.ext ?_
  rw [hermiteWeightInvL2, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℝ ℝ)
    ((memLp_top_hermiteWeight_inv hσ hT).toLp _) (hg.toLp g),
    (memLp_top_hermiteWeight_inv hσ hT).coeFn_toLp, hg.coeFn_toLp,
    (memLp_div_hermiteWeight hσ hT hg).coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h4, ContinuousLinearMap.mul_apply', h2, h3, div_eq_mul_inv, mul_comm]

/-- `(W̃^σ)⁻¹ K_n^σ(· − kT) = Q_n^σ(· − kT)`, by the periodicity of `W̃^σ`. -/
theorem hermiteWeightInvL2_hermiteTransformLp {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (n : ℕ)
    (k : ℤ) : hermiteWeightInvL2 hσ hT (hermiteTransformLp σ n (k * T)) =
      (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _ := by
  rw [hermiteTransformLp, hermiteWeightInvL2_toLp]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  simp only [hermitePattern, hermiteWeight_sub_int_mul]

/-- **The pattern-function expansion in the window `k`** [BDeSS03, §2], from (2) divided by
`W̃^σ`: `Ṽ^σ(x − kT) L(x) / W̃^σ(x) = ∑ₙ L_n^σ(kT) Q_n^σ(x − kT)` in `L²(ℝ)`, for `L ∈ L²(ℝ)`. -/
theorem hasSum_hermiteCoefficient_smul_hermitePattern {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : ℝ → ℝ} (hL : MemLp L 2 volume) (k : ℤ) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) •
        (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      ((memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _) := by
  have h := (hasSum_hermiteCoefficient_smul_hermiteTransformLp hσ
    (memLp_hermiteWindow_sub_mul σ hL (k * T))).mapL (hermiteWeightInvL2 hσ hT)
  simpa only [map_smul, hermiteWeightInvL2_hermiteTransformLp, hermiteWeightInvL2_toLp] using h

/-- **The windowed pieces reassemble the signal** [BDeSS03, (1)], in `L²(ℝ)`:
`∑_{k ∈ ℤ} Ṽ^σ(x − kT) L(x) / W̃^σ(x) = L(x)` for `L ∈ L²(ℝ)`, by dominated convergence. -/
theorem hasSum_hermiteWindow_mul_div_hermiteWeight {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : ℝ → ℝ} (hL : MemLp L 2 volume) :
    HasSum (fun k : ℤ =>
        (memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _)
      (hL.toLp L) := by
  set g : ℤ → ℝ → ℝ := fun k x => hermiteWindow σ (x - k * T) * L x / hermiteWeight σ T x
  set F : ℤ → Lp ℝ 2 (volume : Measure ℝ) := fun k =>
    (memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _
  have hF : ∀ k, (F k : ℝ → ℝ) =ᵐ[volume] g k := fun k => MemLp.coeFn_toLp _
  have hS : ∀ᵐ x ∂volume, ∀ s : Finset ℤ,
      (⇑(∑ k ∈ s, F k) : ℝ → ℝ) x = ∑ k ∈ s, g k x := by
    rw [ae_all_iff]
    intro s
    filter_upwards [Lp.coeFn_fun_finsetSum s F, ae_all_iff.2 hF] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun k _ => h2 k
  have hpt : ∀ x, HasSum (fun k => g k x) (L x) := fun x =>
    (hasSum_hermiteWeight_inv_mul hσ hT L x).congr_fun fun k => by simp only [g]; ring
  refine tendsto_Lp_of_dominated (B := fun x => |L x|) hL.abs (fun s => ?_) ?_
  · filter_upwards [hS, hL.coeFn_toLp] with x h1 h2
    rw [h1 s, h2]
    have hW := hermiteWeight_pos hσ hT x
    have hsum : ∑ k ∈ s, g k x = L x * ((∑ k ∈ s, hermiteWindow σ (x - k * T)) /
        hermiteWeight σ T x) := by
      simp only [g, Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have h0 : 0 ≤ (∑ k ∈ s, hermiteWindow σ (x - k * T)) / hermiteWeight σ T x :=
      div_nonneg (Finset.sum_nonneg fun k _ => (hermiteWindow_pos hσ _).le) hW.le
    have h1 : (∑ k ∈ s, hermiteWindow σ (x - k * T)) / hermiteWeight σ T x ≤ 1 :=
      (div_le_one hW).2 ((summable_hermiteWindow_sub hσ hT x).sum_le_tsum s
        fun k _ => (hermiteWindow_pos hσ _).le)
    rw [hsum, show L x * ((∑ k ∈ s, hermiteWindow σ (x - k * T)) / hermiteWeight σ T x) - L x =
      L x * ((∑ k ∈ s, hermiteWindow σ (x - k * T)) / hermiteWeight σ T x - 1) by ring, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_le]; constructor <;> linarith
  · filter_upwards [hS, hL.coeFn_toLp] with x h1 h2
    simp only [h1, h2]
    exact hpt x

/-- **Bessel's inequality for partial sums**: `‖∑_{i ∈ s} ⟪vᵢ, x⟫ vᵢ‖ ≤ ‖x‖` for an orthonormal
family `v` of a real inner product space. -/
theorem norm_sum_inner_smul_le_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v) (x : E) (s : Finset ι) :
    ‖∑ i ∈ s, inner ℝ (v i) x • v i‖ ≤ ‖x‖ := by
  have h1 : ‖∑ i ∈ s, inner ℝ (v i) x • v i‖ ^ 2 = ∑ i ∈ s, ‖inner ℝ (v i) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conj_trivial, Real.norm_eq_abs, sq_abs, sq]
  have h2 := hv.sum_inner_products_le (x := x) (s := s)
  rw [← h1] at h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **Bessel's inequality for a partial window expansion**:
`‖∑_{n ∈ s} L_n^σ(a) K_n^σ(· − a)‖ ≤ ‖Ṽ^σ(· − a) L‖`. -/
theorem norm_sum_hermiteCoefficient_smul_le {σ : ℝ} (hσ : 0 < σ) {L : ℝ → ℝ} {a : ℝ}
    (hL : MemLp (fun x => hermiteWindow σ (x - a) * L x) 2 volume) (s : Finset ℕ) :
    ‖∑ n ∈ s, hermiteCoefficient σ L n a • hermiteTransformLp σ n a‖ ≤ ‖hL.toLp _‖ := by
  simp_rw [hermiteCoefficient_eq_inner σ _ hL]
  exact norm_sum_inner_smul_le_of_orthonormal (orthonormal_hermiteTransformLp hσ a) _ s

/-- The terms of the pattern-function expansion are bounded by
`‖(W̃^σ)⁻¹‖ ‖Ṽ^σ(· − kT) L‖`. -/
theorem norm_hermiteCoefficient_smul_hermitePattern_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : ℝ → ℝ} (hL : MemLp L 2 volume) (n : ℕ) (k : ℤ) :
    ‖hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _‖ ≤
      ‖hermiteWeightInvL2 hσ hT‖ * ‖(memLp_hermiteWindow_sub_mul σ hL (k * T)).toLp _‖ := by
  rw [← hermiteWeightInvL2_hermiteTransformLp hσ hT n k, ← map_smul, ← Finset.sum_singleton
    (fun n => hermiteCoefficient σ L n (k * T) • hermiteTransformLp σ n (k * T)) n]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
    (norm_sum_hermiteCoefficient_smul_le hσ _ _) (norm_nonneg _))

/-- For a signal in the amalgam space `ℓ¹(L²)` of the windows, `∑_k ‖Ṽ^σ(· − kT) L‖ < ∞`, the
sums `∑_{k ∈ ℤ} L_n^σ(kT) Q_n^σ(x − kT)` converge in `L²(ℝ)` for each order `n`. -/
theorem summable_hermiteCoefficient_smul_hermitePattern {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : ℝ → ℝ} (hL : MemLp L 2 volume)
    (hs : Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)) (n : ℕ) :
    Summable fun k : ℤ =>
      hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _ := by
  refine Summable.of_norm_bounded (hs.mul_left ‖hermiteWeightInvL2 hσ hT‖) fun k => ?_
  have h := norm_hermiteCoefficient_smul_hermitePattern_le hσ hT hL n k
  rwa [norm_toLp_eq_sqrt_integral] at h

/-- **The pattern-function expansion in the paper's order** [BDeSS03, §2]:
`L(x) = ∑_{n=0}^∞ ∑_{k=−∞}^{+∞} L_n^σ(kT) Q_n^σ(x − kT)` in `L²(ℝ)`, for a signal `L ∈ L²(ℝ)`
with `∑_k ‖Ṽ^σ(· − kT) L‖_{L²} < ∞`: the inner sums by
`summable_hermiteCoefficient_smul_hermitePattern`, the outer one by Tannery's theorem from the
window-wise expansions and `hasSum_hermiteWindow_mul_div_hermiteWeight`. -/
theorem hasSum_tsum_hermiteCoefficient_smul_hermitePattern {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : ℝ → ℝ} (hL : MemLp L 2 volume)
    (hs : Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)) :
    HasSum (fun n => ∑' k : ℤ,
        hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      (hL.toLp L) := by
  have hs' : Summable fun k : ℤ =>
      ‖hermiteWeightInvL2 hσ hT‖ * ‖(memLp_hermiteWindow_sub_mul σ hL (k * T)).toLp _‖ := by
    simp_rw [norm_toLp_eq_sqrt_integral]; exact hs.mul_left _
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter (Finset ℕ)))
    (f := fun (s : Finset ℕ) (k : ℤ) => ∑ n ∈ s,
      hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
    hs' (fun k => hasSum_hermiteCoefficient_smul_hermitePattern hσ hT hL k)
    (Eventually.of_forall fun s k => by
      simp_rw [← hermiteWeightInvL2_hermiteTransformLp hσ hT _ k, ← map_smul, ← map_sum]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_sum_hermiteCoefficient_smul_le hσ _ _) (norm_nonneg _)))
  rw [(hasSum_hermiteWindow_mul_div_hermiteWeight hσ hT hL).tsum_eq] at h
  refine h.congr fun s => ?_
  exact Summable.tsum_finsetSum fun n _ =>
    summable_hermiteCoefficient_smul_hermitePattern hσ hT hL hs n

/-! ### The uniqueness of the `G_n^σ` -/

/-- `G_n^σ` as a real polynomial: `(2ⁿ n!)^{−1/2} 2^{n/2} Heₙ(√2 X/σ)`. -/
def hermiteTransformPolynomial (σ : ℝ) (n : ℕ) : ℝ[X] :=
  C ((√(2 ^ n * (n.factorial : ℝ)))⁻¹ * √2 ^ n) *
    ((hermite n).map (algebraMap ℤ ℝ)).comp (C (√2 / σ) * X)

/-- `hermiteTransformPolynomial σ n` evaluates to `G_n^σ`. -/
theorem eval_hermiteTransformPolynomial (σ : ℝ) (n : ℕ) (x : ℝ) :
    (hermiteTransformPolynomial σ n).eval x = hermiteTransformPoly σ n x := by
  rw [hermiteTransformPolynomial, hermiteTransformPoly, physHermite, eval_mul, eval_C, eval_comp,
    eval_mul, eval_C, eval_X, eval_map_algebraMap, mul_assoc,
    show √2 / σ * x = √2 * (x / σ) by ring]

/-- `G_n^σ` has degree `n`. -/
theorem natDegree_hermiteTransformPolynomial {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (hermiteTransformPolynomial σ n).natDegree = n := by
  have h1 : (√(2 ^ n * (n.factorial : ℝ)))⁻¹ * √2 ^ n ≠ 0 := by
    have : 0 < √(2 ^ n * (n.factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
    positivity
  have h2 : √2 / σ ≠ 0 := by positivity
  rw [hermiteTransformPolynomial, natDegree_C_mul h1, natDegree_comp, natDegree_C_mul_X _ h2,
    (hermite_monic n).natDegree_map, natDegree_hermite, mul_one]

/-- `G_n^σ` has a positive leading coefficient `2ⁿ / ((2ⁿ n!)^{1/2} σⁿ)`. -/
theorem leadingCoeff_hermiteTransformPolynomial {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    0 < (hermiteTransformPolynomial σ n).leadingCoeff := by
  have h2 : √2 / σ ≠ 0 := by positivity
  rw [hermiteTransformPolynomial, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp (by rw [natDegree_C_mul_X _ h2]; exact one_ne_zero), leadingCoeff_C_mul_X,
    (hermite_monic n).map _ |>.leadingCoeff, one_mul, (hermite_monic n).natDegree_map,
    natDegree_hermite]
  have : 0 < √(2 ^ n * (n.factorial : ℝ)) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- `(Ṽ^σ)² r` is integrable for every real polynomial `r`. -/
theorem integrable_hermiteWindow_sq_mul_eval {σ : ℝ} (hσ : 0 < σ) (r : ℝ[X]) :
    Integrable fun x => hermiteWindow σ x ^ 2 * r.eval x := by
  simp_rw [eval_eq_sum_range, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / σ ^ 2) (by positivity)
    (s := (i : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) i; linarith)
  refine (h.const_mul ((√π * σ)⁻¹ * r.coeff i)).congr (ae_of_all _ fun x => ?_)
  simp only [hermiteWindow_sq hσ.le, Real.rpow_natCast]
  rw [show -(1 / σ ^ 2) * x ^ 2 = -x ^ 2 / σ ^ 2 by ring]
  ring

/-- The form `B(p, q) = ∫ (Ṽ^σ)² p q` on `ℝ[X]`. -/
def hermiteWindowForm {σ : ℝ} (hσ : 0 < σ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x, hermiteWindow σ x ^ 2 * (p * q).eval x)
    (fun p₁ p₂ q => by
      rw [← integral_add (integrable_hermiteWindow_sq_mul_eval hσ _)
        (integrable_hermiteWindow_sq_mul_eval hσ _)]
      congr 1; funext x; simp only [add_mul, eval_add]; ring)
    (fun c p q => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x; simp only [smul_mul_assoc, eval_smul, smul_eq_mul]; ring)
    (fun p q₁ q₂ => by
      rw [← integral_add (integrable_hermiteWindow_sq_mul_eval hσ _)
        (integrable_hermiteWindow_sq_mul_eval hσ _)]
      congr 1; funext x; simp only [mul_add, eval_add])
    (fun c p q => by
      rw [smul_eq_mul, ← integral_const_mul]
      congr 1; funext x; simp only [mul_smul_comm, eval_smul, smul_eq_mul]; ring)

/-- `B(p, q) = ∫ (Ṽ^σ)² p q`. -/
theorem hermiteWindowForm_apply {σ : ℝ} (hσ : 0 < σ) (p q : ℝ[X]) :
    hermiteWindowForm hσ p q = ∫ x, hermiteWindow σ x ^ 2 * p.eval x * q.eval x := by
  simp only [hermiteWindowForm, LinearMap.mk₂_apply, eval_mul, mul_assoc]

/-- The form `∫ (Ṽ^σ)² p q` is positive definite on `ℝ[X]`. -/
theorem hermiteWindowForm_pos {σ : ℝ} (hσ : 0 < σ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < hermiteWindowForm hσ p p := by
  rw [hermiteWindowForm_apply]
  have hcont : Continuous fun x => hermiteWindow σ x ^ 2 * p.eval x * p.eval x := by
    have := continuous_hermiteWindow σ
    fun_prop
  have hint : Integrable fun x => hermiteWindow σ x ^ 2 * p.eval x * p.eval x :=
    (integrable_hermiteWindow_sq_mul_eval hσ (p * p)).congr
      (ae_of_all _ fun x => by simp only [eval_mul]; ring)
  rw [integral_pos_iff_support_of_nonneg (fun x => by
    simp only [Pi.zero_apply, mul_assoc]; exact mul_nonneg (sq_nonneg _) (mul_self_nonneg _)) hint]
  obtain ⟨x, hx⟩ : ∃ x, p.eval x ≠ 0 := by
    by_contra! h
    exact hp (Polynomial.funext fun x => by simp [h x])
  refine hcont.isOpen_support.measure_pos volume ⟨x, ?_⟩
  simp only [Function.mem_support]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hermiteWindow_pos hσ x).ne') hx) hx

/-- **"These uniquely determined polynomials"** [BDeSS03, §2]: polynomials `pₙ` of degree `n`
with positive leading coefficients, orthonormal for `(Ṽ^σ)²`, are the `G_n^σ`. -/
theorem eval_eq_hermiteTransformPoly_of_orthonormal {σ : ℝ} (hσ : 0 < σ) {p : ℕ → ℝ[X]}
    (hp : ∀ n, (p n).natDegree = n) (hpl : ∀ n, 0 < (p n).leadingCoeff)
    (hpo : ∀ m n, ∫ x, hermiteWindow σ x ^ 2 * (p m).eval x * (p n).eval x =
      if m = n then 1 else 0) (n : ℕ) (x : ℝ) :
    (p n).eval x = hermiteTransformPoly σ n x := by
  rw [← eval_hermiteTransformPolynomial]
  congr 1
  refine eq_of_orthonormal_of_natDegree (B := hermiteWindowForm hσ) (fun p q => ?_)
    (fun p hp => hermiteWindowForm_pos hσ hp) hp (natDegree_hermiteTransformPolynomial hσ) hpl
    (leadingCoeff_hermiteTransformPolynomial hσ) (fun m n => by rw [hermiteWindowForm_apply, hpo])
    (fun m n => ?_) n
  · simp only [hermiteWindowForm_apply]; congr 1; funext x; ring
  · simp only [hermiteWindowForm_apply, eval_hermiteTransformPolynomial]
    exact integral_hermiteWindow_sq_mul_hermiteTransformPoly hσ m n

/-- **Signals of bounded support satisfy the amalgam condition** of
`hasSum_tsum_hermiteCoefficient_smul_hermitePattern`: for `L ∈ L²(ℝ)` vanishing outside
`[−R, R]`, `∑_k ‖Ṽ^σ(· − kT) L‖_{L²} < ∞`. -/
theorem summable_sqrt_integral_of_bounded_support {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : ℝ → ℝ} (hL : MemLp L 2 volume) {R : ℝ} (hR : ∀ x, R < |x| → L x = 0) :
    Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2) := by
  set C := (√(√π * σ))⁻¹ * rexp (σ ^ 2 / 2) * rexp R
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun k => ?_)
    ((summable_exp_neg_mul_abs_int hT).mul_left (C * √(∫ x, L x ^ 2)))
  have hle : ∀ x, (hermiteWindow σ (x - k * T) * L x) ^ 2 ≤
      (C * rexp (-(T * |(k : ℝ)|))) ^ 2 * L x ^ 2 := fun x => by
    rcases le_or_gt |x| R with hx | hx
    · rw [mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hermiteWindow_nonneg σ _) ?_ 2)
        (sq_nonneg _)
      refine (hermiteWindow_sub_le hσ hT x k).trans ?_
      gcongr
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) (by positivity)
    · rw [hR x hx]; simp
  have hint : Integrable fun x => L x ^ 2 := hL.integrable_sq
  calc √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)
      ≤ √(∫ x, (C * rexp (-(T * |(k : ℝ)|))) ^ 2 * L x ^ 2) := by
        refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          (hint.const_mul _) (ae_of_all _ hle))
    _ = C * √(∫ x, L x ^ 2) * rexp (-(T * |(k : ℝ)|)) := by
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring

end ClassicalAnalysis
