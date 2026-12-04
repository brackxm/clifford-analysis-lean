/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionInfinityExamples
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# The exponential function of a quaternion variable

[Bra79]: `exp(x) = ∑ₙ (1/n!) ∑_{(l) ∈ {1,2,3}ⁿ} z_{l₁}(x) ⋯ z_{lₙ}(x)` (`quaternionExp`), the
Taylor series in Fueter's polynomials with all coefficients `e₀`. It is the exponential of the
quaternion `W(x) = z₁ + z₂ + z₃ = (x₁ + x₂ + x₃) − x₀(e₁ + e₂ + e₃)` (`quaternionExp_eq_exp`), since
the sum over all sequences of the products is `Wⁿ` (`sum_fueterProduct_eq_pow`). Hence the series
converges absolutely and locally uniformly (Theorem 3), `exp(x + y) = exp(x) exp(y)`, the values
`W(x)` all commuting (Property 1), and
`exp(x) = e^{x₁+x₂+x₃}(cos(√3 x₀) − (sin(√3 x₀)/√3)(e₁ + e₂ + e₃))` (Property 4). From the closed form,
`∂₀ exp = −u exp = −exp u` and `∂ₗ exp = exp`, `u = e₁ + e₂ + e₃`, so `exp` is two-sided-`(1)`-entire
(Property 2) and `d/dx exp = exp d/dx = exp` for `d/dx = (1/3) u ∂₀` (Theorem 4); it has no limit at
`∞`, where it has an isolated non-`(1)`-monogenic point with residue `0` (Property 3).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ

/-- `u = e₁ + e₂ + e₃`, `quaternionU 1`. -/
theorem quaternionU_one : quaternionU 1 = ⟨0, 1, 1, 1⟩ := by
  ext <;> simp [quaternionU, quaternionImagUnit, Fin.sum_univ_three]

theorem quaternionU_one_mul_self : quaternionU 1 * quaternionU 1 = (-3 : ℝ) • (1 : ℍ) := by
  rw [quaternionU_one]; ext <;> simp; norm_num

/-- `W(x) = z₁ + z₂ + z₃ = (x₁ + x₂ + x₃) − x₀ u`. -/
theorem quaternionW_one_eq (x : EuclideanPoint 4) :
    quaternionW 1 x = (x 1 + x 2 + x 3) • (1 : ℍ) - x 0 • quaternionU 1 := by
  rw [quaternionW_eq, Fin.sum_univ_three]
  ext <;> simp

/-- **`∑_{(l) ∈ {1,2,3}ⁿ} z_{l₁} ⋯ z_{lₙ} = Wⁿ`**. -/
theorem sum_fueterProduct_eq_pow : ∀ (n : ℕ) (x : EuclideanPoint 4),
    ∑ s : Fin n → Fin 3, fueterProduct s x = quaternionW 1 x ^ n
  | 0, x => by simp [fueterProduct]
  | n + 1, x => by
    rw [pow_succ', ← sum_fueterProduct_eq_pow n x, quaternionW, Finset.sum_mul_sum,
      ← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, fueterProduct_cons, Pi.one_apply, one_smul]

/-- **[Bra79, Definition 3]**: `exp(x) = ∑ₙ (1/n!) ∑_{(l)} z_{l₁}(x) ⋯ z_{lₙ}(x)`. -/
def quaternionExp (x : EuclideanPoint 4) : ℍ :=
  ∑' n, (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x

/-- **`exp(x)` is the quaternion exponential of `W(x)`**. -/
theorem quaternionExp_eq_exp (x : EuclideanPoint 4) :
    quaternionExp x = NormedSpace.exp (quaternionW 1 x) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  simp [quaternionExp, sum_fueterProduct_eq_pow]

/-! ## The closed form -/

/-- The closed form `G(s, a) = eˢ (cos(√3 a) − (sin(√3 a)/√3) u)`. -/
def quaternionExpForm (s a : ℝ) : ℍ :=
  Real.exp s • (Real.cos (Real.sqrt 3 * a) • (1 : ℍ) -
    (Real.sin (Real.sqrt 3 * a) / Real.sqrt 3) • quaternionU 1)

theorem norm_quaternionU_one : ‖quaternionU 1‖ = Real.sqrt 3 := by
  rw [← Real.sqrt_sq (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self, quaternionU_one]
  simp [Quaternion.normSq_def']
  norm_num

theorem sin_mul_abs_div_mul (c t : ℝ) :
    Real.sin (c * |t|) / |t| * t = Real.sin (c * t) := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have ht : t ≠ 0 := h.ne
    rw [abs_of_neg h, mul_neg, Real.sin_neg]
    field_simp
  · simp
  · have ht : t ≠ 0 := h.ne'
    rw [abs_of_pos h]
    field_simp

/-- **[Bra79, Property 4]**: `exp(x) = e^{x₁+x₂+x₃}(cos(x₀√3) e₀ + sin(x₀√3)(−(1/√3) ∑ eᵢ))`. -/
theorem quaternionExp_eq_form (x : EuclideanPoint 4) :
    quaternionExp x = quaternionExpForm (x 1 + x 2 + x 3) (x 0) := by
  set q := quaternionW 1 x
  have hq : q = (x 1 + x 2 + x 3) • (1 : ℍ) - x 0 • quaternionU 1 := quaternionW_one_eq x
  have hre : q.re = x 1 + x 2 + x 3 := by rw [hq, quaternionU_one]; simp
  have him : q.im = -(x 0 • quaternionU 1) := by
    rw [hq, quaternionU_one]; ext <;> simp
  have hn : ‖q.im‖ = Real.sqrt 3 * |x 0| := by
    rw [him, norm_neg, norm_smul, norm_quaternionU_one, Real.norm_eq_abs, mul_comm]
  rw [quaternionExp_eq_exp, Quaternion.exp_eq, hre, hn, him, ← Real.exp_eq_exp_ℝ, quaternionExpForm]
  congr 1
  have hc : Real.cos (Real.sqrt 3 * |x 0|) = Real.cos (Real.sqrt 3 * x 0) := by
    rw [show Real.sqrt 3 * |x 0| = |Real.sqrt 3 * x 0| by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3)], Real.cos_abs]
  have key : Real.sin (Real.sqrt 3 * |x 0|) / (Real.sqrt 3 * |x 0|) * -x 0 =
      -(Real.sin (Real.sqrt 3 * x 0) / Real.sqrt 3) := by
    have h := sin_mul_abs_div_mul (Real.sqrt 3) (x 0)
    calc Real.sin (Real.sqrt 3 * |x 0|) / (Real.sqrt 3 * |x 0|) * -x 0 =
        -(Real.sin (Real.sqrt 3 * |x 0|) / |x 0| * x 0) / Real.sqrt 3 := by ring
      _ = _ := by rw [h]; ring
  rw [hc, quaternionU_one]
  ext <;> simp <;> linarith [key]

/-! ## Derivatives -/

theorem quaternionExp_funext :
    quaternionExp = fun x => quaternionExpForm (x 1 + x 2 + x 3) (x 0) :=
  funext quaternionExp_eq_form

theorem contDiff_quaternionExp : ContDiff ℝ ∞ quaternionExp := by
  rw [quaternionExp_funext]; unfold quaternionExpForm; fun_prop

/-- A partial derivative read off a line. -/
theorem quaternionPartial_eq_of_hasDerivAt {f : EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (hf : DifferentiableAt ℝ f x) {j : Fin 4} {d : ℍ}
    (h : HasDerivAt (fun t : ℝ => f (x + t • standardBasisVector j)) d 0) :
    quaternionPartial j f x = d := by
  have hl : HasDerivAt (fun t : ℝ => x + t • standardBasisVector j) (standardBasisVector j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (standardBasisVector j)).const_add x
  have hf' : DifferentiableAt ℝ f (x + (0 : ℝ) • standardBasisVector j) := by simpa using hf
  have := hf'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  simp only [zero_smul, add_zero] at this
  exact this.unique h

theorem quaternionExpForm_mul_comm (s a : ℝ) :
    quaternionExpForm s a * quaternionU 1 = quaternionU 1 * quaternionExpForm s a := by
  simp only [quaternionExpForm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one]

theorem hasDerivAt_quaternionExpForm_fst (s a t : ℝ) :
    HasDerivAt (fun r => quaternionExpForm (s + r) a) (quaternionExpForm (s + t) a) t := by
  unfold quaternionExpForm
  simpa using ((Real.hasDerivAt_exp (s + t)).comp t ((hasDerivAt_id t).const_add s)).smul_const
    (Real.cos (Real.sqrt 3 * a) • (1 : ℍ) - (Real.sin (Real.sqrt 3 * a) / Real.sqrt 3) • quaternionU 1)

theorem hasDerivAt_quaternionExpForm_snd (s a t : ℝ) :
    HasDerivAt (fun r => quaternionExpForm s (a + r)) (-(quaternionU 1 * quaternionExpForm s (a + t))) t := by
  have hl : HasDerivAt (fun r : ℝ => Real.sqrt 3 * (a + r)) (Real.sqrt 3) t := by
    simpa using ((hasDerivAt_id t).const_add a).const_mul (Real.sqrt 3)
  have hc := (hl.cos).smul_const (1 : ℍ)
  have hs := ((hl.sin).div_const (Real.sqrt 3)).smul_const (quaternionU 1)
  have h := (hc.sub hs).const_smul (Real.exp s)
  unfold quaternionExpForm
  convert h using 1
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ≠ 0 := by positivity
  rw [quaternionU_one]
  ext <;> simp
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem quaternionPartial_zero_quaternionExp (x : EuclideanPoint 4) :
    quaternionPartial 0 quaternionExp x = -(quaternionU 1 * quaternionExp x) := by
  refine quaternionPartial_eq_of_hasDerivAt (contDiff_quaternionExp.differentiable (by simp) x) ?_
  have h := hasDerivAt_quaternionExpForm_snd (x 1 + x 2 + x 3) (x 0) 0
  rw [add_zero, ← quaternionExp_eq_form] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show quaternionExp (x + t • standardBasisVector 0) = _
  rw [quaternionExp_eq_form]
  simp [standardBasisVector]

theorem quaternionPartial_succ_quaternionExp (l : Fin 3) (x : EuclideanPoint 4) :
    quaternionPartial l.succ quaternionExp x = quaternionExp x := by
  refine quaternionPartial_eq_of_hasDerivAt (contDiff_quaternionExp.differentiable (by simp) x) ?_
  have h := hasDerivAt_quaternionExpForm_fst (x 1 + x 2 + x 3) (x 0) 0
  rw [add_zero, ← quaternionExp_eq_form] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show quaternionExp (x + t • standardBasisVector l.succ) = _
  rw [quaternionExp_eq_form]
  fin_cases l <;> simp [standardBasisVector] <;> ring_nf

/-- **[Bra79, Property 2]**: `exp` is two-sided-`(1)`-entire, `D exp = exp D = 0` in `ℝ⁴`. -/
theorem quaternionDirac_quaternionExp (x : EuclideanPoint 4) :
    quaternionDirac quaternionExp x = 0 ∧ quaternionRightDirac quaternionExp x = 0 := by
  have h1 : quaternionPartial 1 quaternionExp x = quaternionExp x := quaternionPartial_succ_quaternionExp 0 x
  have h2 : quaternionPartial 2 quaternionExp x = quaternionExp x := quaternionPartial_succ_quaternionExp 1 x
  have h3 : quaternionPartial 3 quaternionExp x = quaternionExp x := quaternionPartial_succ_quaternionExp 2 x
  have hc := quaternionExpForm_mul_comm (x 1 + x 2 + x 3) (x 0)
  rw [← quaternionExp_eq_form] at hc
  have hsum : -(⟨0, 1, 1, 1⟩ : ℍ) + ⟨0, 1, 0, 0⟩ + ⟨0, 0, 1, 0⟩ + ⟨0, 0, 0, 1⟩ = 0 := by
    ext <;> simp
  constructor
  · rw [quaternionDirac, quaternionPartial_zero_quaternionExp, h1, h2, h3, quaternionU_one,
      ← neg_mul, ← add_mul, ← add_mul, ← add_mul, hsum, zero_mul]
  · rw [quaternionRightDirac, quaternionPartial_zero_quaternionExp, h1, h2, h3, ← hc, quaternionU_one,
      ← mul_neg, ← mul_add, ← mul_add, ← mul_add, hsum, mul_zero]

/-! ## Convergence -/

theorem norm_quaternionZ_le (l : Fin 3) (x : EuclideanPoint 4) :
    ‖quaternionZ l x‖ ≤ euclideanNorm x := by
  rw [← Real.sqrt_sq (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self, euclideanNorm,
    euclideanNormSq]
  refine Real.sqrt_le_sqrt ?_
  fin_cases l <;> simp [quaternionZ, quaternionImagUnit, Quaternion.normSq_def', Fin.sum_univ_four] <;>
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

theorem norm_fueterProduct_le : ∀ {n : ℕ} (s : Fin n → Fin 3) (x : EuclideanPoint 4),
    ‖fueterProduct s x‖ ≤ euclideanNorm x ^ n
  | 0, _, _ => by simp [fueterProduct]
  | n + 1, s, x => by
    rw [← Fin.cons_self_tail s, fueterProduct_cons, norm_mul, pow_succ']
    exact mul_le_mul (norm_quaternionZ_le _ x) (norm_fueterProduct_le _ x) (norm_nonneg _)
      (euclideanNorm_nonneg x)

theorem norm_sum_fueterProduct_le (n : ℕ) (x : EuclideanPoint 4) :
    ‖(n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x‖ ≤
      (3 * euclideanNorm x) ^ n / n.factorial := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine (Finset.sum_le_sum fun s _ => norm_fueterProduct_le s x).trans (le_of_eq ?_)
  simp

/-- **[Bra79, Theorem 3]**: the series `∑ₙ ∑_{(l)} (1/n!) z_{l₁}(x) ⋯ z_{lₙ}(x)`, considered as a
multiple series, converges absolutely in `ℝ⁴`, and uniformly on the compact subsets of `ℝ⁴`. -/
theorem summable_norm_fueterProduct (x : EuclideanPoint 4) :
    Summable fun p : (Σ n : ℕ, Fin n → Fin 3) =>
      ‖((p.1.factorial : ℝ)⁻¹) • fueterProduct p.2 x‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    (f := fun p : (Σ n : ℕ, Fin n → Fin 3) => (p.1.factorial : ℝ)⁻¹ * euclideanNorm x ^ p.1) ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (norm_fueterProduct_le _ x) (by positivity)
  · refine (summable_sigma_of_nonneg fun _ => mul_nonneg (by positivity)
      (pow_nonneg (euclideanNorm_nonneg x) _)).2 ⟨fun n => (hasSum_fintype _).summable,
      ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    convert Real.summable_pow_div_factorial (3 * euclideanNorm x) using 2 with n
    push_cast
    ring

theorem tendstoUniformlyOn_quaternionExp {K : Set (EuclideanPoint 4)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N,
      (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3, fueterProduct s x) quaternionExp atTop K := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := euclideanNorm)
    continuous_euclideanNorm.continuousOn
  refine tendstoUniformlyOn_tsum_nat (Real.summable_pow_div_factorial (3 * R)) fun n x hx => ?_
  refine (norm_sum_fueterProduct_le n x).trans ?_
  have h := hR x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg x)] at h
  have h0 : 0 ≤ 3 * euclideanNorm x := by have := euclideanNorm_nonneg x; linarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 (by linarith) n) (by positivity)

/-! ## Properties 1 and 3 -/

theorem quaternionW_one_add (x y : EuclideanPoint 4) :
    quaternionW 1 (x + y) = quaternionW 1 x + quaternionW 1 y := by
  simp only [quaternionW_one_eq, Pi.add_apply]
  module

theorem commute_quaternionW_one (x y : EuclideanPoint 4) :
    Commute (quaternionW 1 x) (quaternionW 1 y) := by
  rw [Commute, SemiconjBy, quaternionW_one_eq, quaternionW_one_eq]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- **[Bra79, Property 1]**: `exp(x + y) = exp(x) exp(y) = exp(y) exp(x)`. -/
theorem quaternionExp_add (x y : EuclideanPoint 4) :
    quaternionExp (x + y) = quaternionExp x * quaternionExp y ∧
      quaternionExp (x + y) = quaternionExp y * quaternionExp x := by
  let _ : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  simp only [quaternionExp_eq_exp, quaternionW_one_add]
  exact ⟨NormedSpace.exp_add_of_commute (commute_quaternionW_one x y),
    by rw [add_comm]; exact NormedSpace.exp_add_of_commute (commute_quaternionW_one y x)⟩

/-- **[Bra79, Property 3]**: `exp(x/r)` has no limit as `r → 0+`; `∞` is an isolated
non-`(1)`-monogenic point of `exp`, with residue `Res(∞) = 0`. -/
theorem quaternionExp_infinity :
    (¬ ∃ c, Tendsto quaternionExp (comap euclideanNorm atTop) (𝓝 c)) ∧
      IsQuaternionIsolatedInfinity 1 quaternionExp ∧
      ∀ ρ, 0 < ρ → quaternionResidueInfinity 1 quaternionExp ρ = 0 := by
  have hD : ∀ y, (quaternionDirac^[1] quaternionExp) y = 0 := fun y =>
    (quaternionDirac_quaternionExp y).1
  have hs : ContDiffOn ℝ 1 quaternionExp univ :=
    contDiff_quaternionExp.contDiffOn.of_le (by exact_mod_cast le_top)
  have hlim : ¬ ∃ c, Tendsto quaternionExp (comap euclideanNorm atTop) (𝓝 c) := by
    rintro ⟨c, hc⟩
    have h1 : (Pi.single 1 1 : EuclideanPoint 4) ≠ 0 := by
      intro h; have := congrFun h 1; simp at this
    have hA := (hc.comp (tendsto_smul_comap_euclideanNorm h1)).norm
    have hB : Tendsto (fun t : ℝ => ‖quaternionExp (t • (Pi.single 1 1 : EuclideanPoint 4))‖)
        atTop atTop := by
      refine Real.tendsto_exp_atTop.congr fun t => ?_
      rw [quaternionExp_eq_form, quaternionExpForm]
      simp
    exact not_tendsto_nhds_of_tendsto_atTop hB _ hA
  have hnear : IsQuaternionMonogenicNearInfinity 1 quaternionExp 1 :=
    ⟨one_pos, fun _ _ _ => ⟨hs.mono (subset_univ _), fun y _ => hD y⟩⟩
  refine ⟨hlim, ⟨fun ⟨c, hc⟩ => hlim ⟨c, hc.2.1⟩, 1, hnear⟩, fun ρ hρ => ?_⟩
  obtain ⟨r, hr⟩ := (sum_quaternionResidue_add_quaternionResidueInfinity (k := 1)
    (∅ : Finset Empty) (a := Empty.elim) (by simp) (f := quaternionExp)
    (hs.mono (subset_univ _)) (fun y _ => hD y) hρ (by simp)).exists
  simpa using hr

/-! ## The derivative `d/dx` -/

/-- **[Bra79, Definition 4]**: `df/dx = (1/3)(e₁ + e₂ + e₃) ∂f/∂x₀`. -/
def quaternionDDx (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  (1 / 3 : ℝ) • (quaternionU 1 * quaternionPartial 0 f x)

/-- **[Bra79, Definition 4]**: `f d/dx = (1/3) ∂f/∂x₀ (e₁ + e₂ + e₃)`. -/
def quaternionDDxRight (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  (1 / 3 : ℝ) • (quaternionPartial 0 f x * quaternionU 1)

/-- **[Bra79, Theorem 4]**: `(d/dx) exp = exp (d/dx) = exp` in `ℝ⁴`. -/
theorem quaternionDDx_quaternionExp (x : EuclideanPoint 4) :
    quaternionDDx quaternionExp x = quaternionExp x ∧
      quaternionDDxRight quaternionExp x = quaternionExp x := by
  have hc := quaternionExpForm_mul_comm (x 1 + x 2 + x 3) (x 0)
  rw [← quaternionExp_eq_form] at hc
  have hu := quaternionU_one_mul_self
  constructor
  · rw [quaternionDDx, quaternionPartial_zero_quaternionExp, mul_neg, ← mul_assoc, hu, smul_mul_assoc,
      one_mul, ← neg_smul, smul_smul]
    norm_num
  · rw [quaternionDDxRight, quaternionPartial_zero_quaternionExp, neg_mul, mul_assoc, hc,
      ← mul_assoc, hu, smul_mul_assoc, one_mul, ← neg_smul, smul_smul]
    norm_num

/-! ## The paper's forms -/

/-- [Bra79, Property 4] with `I = −(1/√3)(e₁ + e₂ + e₃)`. -/
theorem quaternionExp_eq_cos_add_sin (x : EuclideanPoint 4) :
    quaternionExp x = Real.exp (x 1 + x 2 + x 3) • (Real.cos (x 0 * Real.sqrt 3) • (1 : ℍ) +
      Real.sin (x 0 * Real.sqrt 3) • (-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ))) := by
  rw [quaternionExp_eq_form, quaternionExpForm, ← quaternionU_one, mul_comm (x 0) (Real.sqrt 3),
    smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 3
  ring

/-- [Bra79, Definition 4]: `df/dx = −(1/√3) I ∂f/∂x₀ = (1/3)(e₁ + e₂ + e₃) ∂f/∂x₀`, and on the right
`f d/dx = −(1/√3) ∂f/∂x₀ I = (1/3) ∂f/∂x₀ (e₁ + e₂ + e₃)`, `I = −(1/√3)(e₁ + e₂ + e₃)`. -/
theorem quaternionDDx_eq (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) :
    (quaternionDDx f x = -(1 / Real.sqrt 3) •
        ((-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ)) * quaternionPartial 0 f x) ∧
      quaternionDDx f x = (1 / 3 : ℝ) • ((⟨0, 1, 1, 1⟩ : ℍ) * quaternionPartial 0 f x)) ∧
    (quaternionDDxRight f x = -(1 / Real.sqrt 3) •
        (quaternionPartial 0 f x * (-(1 / Real.sqrt 3) • (⟨0, 1, 1, 1⟩ : ℍ))) ∧
      quaternionDDxRight f x = (1 / 3 : ℝ) • (quaternionPartial 0 f x * (⟨0, 1, 1, 1⟩ : ℍ))) := by
  have h3 : -(1 / Real.sqrt 3) * -(1 / Real.sqrt 3) = (1 / 3 : ℝ) := by
    rw [neg_mul_neg, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  simp only [quaternionDDx, quaternionDDxRight, quaternionU_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, h3, and_self]

end CliffordAnalysis
