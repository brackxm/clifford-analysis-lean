/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordGegenbauerPolynomial
public import ClassicalAnalysis.Calculus.CoordinateDerivativeIntegral

/-!
# The Clifford–Gegenbauer wavelets: orthogonality and moments

[BDeSS04b, §§4.1–4.2, 5.1–5.2]: for `P₁ ∈ M⁺(k₁)`, `P₂ ∈ M⁺(k₂)`, a real polynomial `p` of degree at most `d < t` in
the vector variable and `d + k₁ + k₂ + 2β − t + m < 0`,

`∫ (p(x) P₁(x))‾ ∂^t((1 + |x|²)^β P₂(x)) dV(x) = 0`

(`cliffordIntegral_conj_vecPolyAct_mul_iterate_smoothDirac_eq_zero`), the identity behind the orthogonality
relations (Propositions 1 and 2, `cliffordIntegral_gegenbauerRadial_orthogonal`,
`cliffordIntegral_gegenbauer_orthogonal`), the zero momentum and the vanishing moments of the wavelets
`ψ_{t,m,k,α} = (1 + |x|²)^α G_{t,m,k,α+t} P_k = (−1)^t ∂^t((1 + |x|²)^{α+t} P_k)` (`cliffordGegenbauerWavelet_eq`).
The proof is the paper's Stokes argument as integration by parts along coordinate lines
(`cliffordIntegral_mul_smoothDirac_eq_neg`, on `ClassicalAnalysis/Calculus/CoordinateDerivativeIntegral.lean`), the
boundary term vanishing by decay, with `∂(p(x)P₁) = (D_μ p)(x) P₁` (`polynomialDirac_vecPolyAct`) lowering the
degree of `p`.  Also: the outer spherical monogenics `x P_k(x)/|x|^{2k+m}` of [BDeSS04b, §3].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Polynomial ClassicalAnalysis Bornology
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## Power bounds -/

/-- `(1 + |x|)^{−r}` is integrable on `ℝᵐ` for `r > m`. -/
theorem integrable_one_add_norm_rpow_euclideanPoint {r : ℝ} (hr : (m : ℝ) < r) :
    Integrable fun x : EuclideanPoint m => (1 + ‖x‖) ^ (-r) :=
  integrable_one_add_norm (by rw [Module.finrank_fin_fun]; exact hr)

theorem one_le_one_add_norm (x : EuclideanPoint m) : 1 ≤ 1 + ‖x‖ := by
  have := norm_nonneg x; linarith

/-- `‖x‖^d ≤ (1 + ‖x‖)^e` for `d ≤ e`. -/
theorem norm_pow_le_one_add_norm_rpow {d : ℕ} {e : ℝ} (hde : (d : ℝ) ≤ e) (x : EuclideanPoint m) :
    ‖x‖ ^ d ≤ (1 + ‖x‖) ^ e := by
  calc ‖x‖ ^ d ≤ (1 + ‖x‖) ^ d := by gcongr; linarith [norm_nonneg x]
    _ = (1 + ‖x‖) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
    _ ≤ (1 + ‖x‖) ^ e := Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm x) hde

/-- `(1 + |x|²)^γ ≤ 2^{−γ} (1 + ‖x‖)^{2γ}` for `γ ≤ 0`. -/
theorem gegenbauerWeight_le {γ : ℝ} (hγ : γ ≤ 0) (x : EuclideanPoint m) :
    gegenbauerWeight γ x ≤ 2 ^ (-γ) * (1 + ‖x‖) ^ (2 * γ) := by
  have h1 : (1 + ‖x‖) ^ 2 / 2 ≤ 1 + euclideanNormSq x := by
    nlinarith [CliffordAnalysis.sq_norm_le_euclideanNormSq x, sq_nonneg (‖x‖ - 1)]
  have hpos : 0 < (1 + ‖x‖) ^ 2 / 2 := by have := one_le_one_add_norm x; positivity
  calc gegenbauerWeight γ x = (1 + euclideanNormSq x) ^ γ := rfl
    _ ≤ ((1 + ‖x‖) ^ 2 / 2) ^ γ := Real.rpow_le_rpow_of_nonpos hpos h1 hγ
    _ = 2 ^ (-γ) * (1 + ‖x‖) ^ (2 * γ) := by
      rw [Real.div_rpow (by positivity) two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul
        (by linarith [one_le_one_add_norm x]), Real.rpow_neg two_pos.le]
      push_cast; ring_nf

/-- **The homogeneous bound**: `‖P(x)‖ ≤ C ‖x‖^d` for `P` homogeneous of degree `d`. -/
theorem exists_norm_realize_le_of_mem_homogeneous {d : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m d) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖𝔈 (cliffordPolynomialRealize m P x)‖ ≤ C * ‖x‖ ^ d := by
  have hc : Continuous fun x => ‖𝔈 (cliffordPolynomialRealize m P x)‖ :=
    ((cliffordPolynomialRealize_smooth P).continuous).norm
  obtain ⟨C₁, hC₁⟩ := (isCompact_sphere (0 : EuclideanPoint m) 1).exists_bound_of_continuousOn hc.continuousOn
  set C := max C₁ 0 + ‖𝔈 (cliffordPolynomialRealize m P 0)‖ with hC
  refine ⟨C, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rcases d with _ | d
    · simp [hC]
    · have h0 := cliffordPolynomialRealize_smul_of_mem_homogeneous hP 0 (0 : EuclideanPoint m)
      simp only [zero_smul, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow, zero_smul] at h0
      rw [h0]; simp
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
    have hxu : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have h1 := hC₁ (‖x‖⁻¹ • x) (by simpa using hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    rw [hxu, cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul, norm_smul, ← hxu,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
    have : C₁ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
    gcongr
    exact h1.trans this

/-- A realization of a homogeneous polynomial of degree `0` is constant, so its partial derivatives vanish. -/
theorem smoothPartial_realize_of_mem_homogeneous_zero {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m 0) (j : Fin m) :
    smoothPartial j (cliffordPolynomialRealize m P) = 0 := by
  have hconst : cliffordPolynomialRealize m P = fun _ => cliffordPolynomialRealize m P 0 := by
    funext x
    have := cliffordPolynomialRealize_smul_of_mem_homogeneous hP 0 x
    simpa using this.symm
  rw [hconst, smoothPartial_const]
  rfl

/-- The conjugation is bounded in coordinates. -/
theorem exists_norm_cliffordConj_le :
    ∃ C, 0 ≤ C ∧ ∀ a : EuclideanCliffordAlgebra m, ‖𝔈 (cliffordConj a)‖ ≤ C * ‖𝔈 a‖ := by
  let L : EuclideanCliffordCoordinates m →L[ℝ] EuclideanCliffordCoordinates m :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ (cliffordConj : EuclideanCliffordAlgebra m →ₗ[ℝ] _) ∘ₗ
      (𝔈).symm.toLinearMap)
  refine ⟨‖L‖, norm_nonneg _, fun a => ?_⟩
  have h := L.le_opNorm (𝔈 a)
  simpa [L] using h

/-! ## Integration by parts -/

/-- **Integration by parts against the Dirac operator**: for smooth `A`, `H` with
`|A|, |∂ⱼA|·(1 + |x|) ≤ C (1 + |x|)^a` and `|H|, |∂ⱼH|·(1 + |x|) ≤ C (1 + |x|)^b`, `a + b − 1 + m < 0`,
`∫ A ∂H = −∫ (A∂) H`, with `A∂ = ∑ⱼ (∂ⱼA) eⱼ` the right Dirac operator. -/
theorem cliffordIntegral_mul_smoothDirac_eq_neg (hm : 0 < m) {A H : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hA : CliffordSmooth A) (hH : CliffordSmooth H) {a b C : ℝ} (hab : a + b - 1 + m < 0)
    (hAb : ∀ x, ‖𝔈 (A x)‖ ≤ C * (1 + ‖x‖) ^ a)
    (hA'b : ∀ j x, ‖𝔈 (smoothPartial j A x)‖ ≤ C * (1 + ‖x‖) ^ (a - 1))
    (hHb : ∀ x, ‖𝔈 (H x)‖ ≤ C * (1 + ‖x‖) ^ b)
    (hH'b : ∀ j x, ‖𝔈 (smoothPartial j H x)‖ ≤ C * (1 + ‖x‖) ^ (b - 1)) :
    cliffordIntegral (fun x => A x * smoothDirac H x) =
      -cliffordIntegral (fun x => smoothRightDirac A x * H x) := by
  set e : Fin m → EuclideanCliffordAlgebra m := fun j => ιₘ (standardBasisVector j) with he
  set Ce : ℝ := ∑ j, ‖𝔈 (e j)‖ with hCe
  have hAd := hA.differentiable_cliffordCoordinates
  have hHd := hH.differentiable_cliffordCoordinates
  -- the vector field `Φⱼ = A eⱼ H` and its coordinate derivative
  have hΦd : ∀ j x, DifferentiableAt ℝ (cliffordCoordinates (fun y => A y * e j * H y)) x := fun j x =>
    ((hA.mul (cliffordSmooth_const (e j))).mul hH).differentiable_cliffordCoordinates x
  have hpartial : ∀ j x, smoothPartial j (fun y => A y * e j * H y) x =
      smoothPartial j A x * e j * H x + A x * e j * smoothPartial j H x := fun j x => by
    have h1 : DifferentiableAt ℝ (cliffordCoordinates (fun y => A y * e j)) x :=
      (hA.mul (cliffordSmooth_const (e j))).differentiable_cliffordCoordinates x
    rw [smoothPartial_mul_apply j h1 (hHd x), smoothPartial_mul_apply j (hAd x)
      (differentiableAt_const _), smoothPartial_const]
    simp only [mul_zero, add_zero]
  have hline : ∀ j x, HasDerivAt (fun t => 𝔈 (A (Function.update x j t) * e j * H (Function.update x j t)))
      (𝔈 (smoothPartial j (fun y => A y * e j * H y) x)) (x j) := fun j x => by
    have hf := (hΦd j x).hasFDerivAt
    have hu := hasDerivAt_update x j (x j)
    have := hf.comp_hasDerivAt_of_eq (x j) hu (Function.update_eq_self j x).symm
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply j _ x (hΦd j x)]
    exact this
  have hmeas : ∀ F : EuclideanPoint m → EuclideanCliffordAlgebra m, Continuous (fun x => 𝔈 (F x)) →
      AEStronglyMeasurable (fun x => 𝔈 (F x)) volume := fun F hF => hF.aestronglyMeasurable
  have hcont_partial : ∀ (F : EuclideanPoint m → EuclideanCliffordAlgebra m), CliffordSmooth F →
      ∀ j, Continuous fun x => 𝔈 (smoothPartial j F x) := fun F hF j => by
    exact ContDiff.continuous (hF.smoothPartial j)
  -- integrability of the products
  have hint_base : Integrable fun x : EuclideanPoint m => (1 + ‖x‖) ^ (a + b - 1) := by
    have := integrable_one_add_norm_rpow_euclideanPoint (m := m) (r := -(a + b - 1)) (by linarith)
    simpa using this
  have hprod : ∀ (F G : EuclideanPoint m → EuclideanCliffordAlgebra m) (c : EuclideanCliffordAlgebra m)
      (p q : ℝ) (D : ℝ), p + q = a + b - 1 → CliffordSmooth F → CliffordSmooth G →
      (∀ x, ‖𝔈 (F x)‖ ≤ D * (1 + ‖x‖) ^ p) → (∀ x, ‖𝔈 (G x)‖ ≤ D * (1 + ‖x‖) ^ q) →
      Integrable fun x => 𝔈 (F x * c * G x) := by
    intro F G c p q D hpq hFc hGc hF hG
    have hD : 0 ≤ D := by have h0 := (norm_nonneg _).trans (hF 0); simpa using h0
    refine (hint_base.const_mul (‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * D * ‖𝔈 c‖) * D)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (ContDiff.continuous ((hFc.mul (cliffordSmooth_const c)).mul hGc)).aestronglyMeasurable
    · have h1 := norm_euclideanCliffordCoordinateEquiv_mul_le (F x * c) (G x)
      have h2 := norm_euclideanCliffordCoordinateEquiv_mul_le (F x) c
      have hp : 0 ≤ (1 + ‖x‖) ^ p := by have := one_le_one_add_norm x; positivity
      have hq : 0 ≤ (1 + ‖x‖) ^ q := by have := one_le_one_add_norm x; positivity
      calc ‖𝔈 (F x * c * G x)‖ ≤ ‖cliffordMulCoord m‖ * ‖𝔈 (F x * c)‖ * ‖𝔈 (G x)‖ := h1
        _ ≤ ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * ‖𝔈 (F x)‖ * ‖𝔈 c‖) * ‖𝔈 (G x)‖ := by gcongr
        _ ≤ ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * (D * (1 + ‖x‖) ^ p) * ‖𝔈 c‖) * (D * (1 + ‖x‖) ^ q) := by
          gcongr; exact hF x; exact hG x
        _ = ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * D * ‖𝔈 c‖) * D * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ q) := by ring
        _ = ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * D * ‖𝔈 c‖) * D * (1 + ‖x‖) ^ (a + b - 1) := by
          rw [← Real.rpow_add (by linarith [one_le_one_add_norm x]), hpq]
  have hAc : Continuous fun x => 𝔈 (A x) := ContDiff.continuous hA
  have hHc : Continuous fun x => 𝔈 (H x) := ContDiff.continuous hH
  have hC0 : 0 ≤ C := by have h0 := (norm_nonneg _).trans (hAb 0); simpa using h0
  -- each `∫ ∂ⱼ Φⱼ = 0`
  have hzero : ∀ j, ∫ x, 𝔈 (smoothPartial j (fun y => A y * e j * H y) x) = 0 := fun j => by
    refine integral_eq_zero_of_hasDerivAt_update (F := fun y => 𝔈 (A y * e j * H y)) j (hline j) ?_ ?_
    · simp only [hpartial, map_add]
      exact (hprod _ _ (e j) (a - 1) b C (by ring) (hA.smoothPartial j) hH (hA'b j) hHb).add
        (hprod _ _ (e j) a (b - 1) C (by ring) hA (hH.smoothPartial j) hAb (hH'b j))
    · -- decay: `‖A eⱼ H‖ ≤ C' (1 + |x|)^{a+b} → 0`
      have hab0 : a + b < 0 := by
        have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) (?_ : Tendsto (fun x : EuclideanPoint m =>
        ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * C * ‖𝔈 (e j)‖) * C * (1 + ‖x‖) ^ (a + b)) (cobounded _) (𝓝 0))
      · have h1 := norm_euclideanCliffordCoordinateEquiv_mul_le (A x * e j) (H x)
        have h2 := norm_euclideanCliffordCoordinateEquiv_mul_le (A x) (e j)
        calc ‖𝔈 (A x * e j * H x)‖ ≤ ‖cliffordMulCoord m‖ * ‖𝔈 (A x * e j)‖ * ‖𝔈 (H x)‖ := h1
          _ ≤ ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * ‖𝔈 (A x)‖ * ‖𝔈 (e j)‖) * ‖𝔈 (H x)‖ := by gcongr
          _ ≤ ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * (C * (1 + ‖x‖) ^ a) * ‖𝔈 (e j)‖) * (C * (1 + ‖x‖) ^ b) := by
            gcongr; exact hAb x; exact hHb x
          _ = _ := by
            rw [Real.rpow_add (by linarith [one_le_one_add_norm x])]; ring
      · rw [show (0 : ℝ) = ‖cliffordMulCoord m‖ * (‖cliffordMulCoord m‖ * C * ‖𝔈 (e j)‖) * C * 0 by ring]
        refine Tendsto.const_mul _ ?_
        have h1 : Tendsto (fun x : EuclideanPoint m => 1 + ‖x‖) (cobounded _) atTop :=
          tendsto_atTop_add_const_left _ _ tendsto_norm_cobounded_atTop
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < -(a + b))).comp h1 |>.congr fun x => by
          simp [neg_neg]
  -- summing over `j`
  have hsum : ∀ x, ∑ j, smoothPartial j (fun y => A y * e j * H y) x =
      smoothRightDirac A x * H x + A x * smoothDirac H x := fun x => by
    rw [Finset.sum_congr rfl fun j _ => hpartial j x]
    simp only [Finset.sum_add_distrib, smoothRightDirac, smoothDirac, Finset.sum_mul, Finset.mul_sum,
      smul_eq_mul, mul_assoc, he]
  have hint1 : Integrable fun x => 𝔈 (smoothRightDirac A x * H x) := by
    simp only [smoothRightDirac, Finset.sum_mul, map_sum]
    refine integrable_finsetSum _ fun j _ => ?_
    have := hprod _ _ (e j) (a - 1) b C (by ring) (hA.smoothPartial j) hH (hA'b j) hHb
    simpa only [mul_assoc] using this
  have hint2 : Integrable fun x => 𝔈 (A x * smoothDirac H x) := by
    simp only [smoothDirac, smul_eq_mul, Finset.mul_sum, map_sum]
    refine integrable_finsetSum _ fun j _ => ?_
    have := hprod _ _ (e j) a (b - 1) C (by ring) hA (hH.smoothPartial j) hAb (hH'b j)
    simpa only [mul_assoc] using this
  have htot : (∫ x, 𝔈 (smoothRightDirac A x * H x)) + ∫ x, 𝔈 (A x * smoothDirac H x) = 0 := by
    rw [← integral_add hint1 hint2]
    have : ∀ x, 𝔈 (smoothRightDirac A x * H x) + 𝔈 (A x * smoothDirac H x) =
        ∑ j, 𝔈 (smoothPartial j (fun y => A y * e j * H y) x) := fun x => by
      rw [← map_sum, hsum, map_add]
    simp only [this]
    rw [integral_finsetSum _ fun j _ => ?_]
    · simp [hzero]
    · simp only [hpartial, map_add]
      exact (hprod _ _ (e j) (a - 1) b C (by ring) (hA.smoothPartial j) hH (hA'b j) hHb).add
        (hprod _ _ (e j) a (b - 1) C (by ring) hA (hH.smoothPartial j) hAb (hH'b j))
  unfold cliffordIntegral
  rw [← map_neg, ← eq_neg_iff_add_eq_zero.2 (by rw [add_comm]; exact htot)]

/-! ## Growth of realizations -/

variable (m) in
/-- `R(x)` grows at most like `(1 + |x|)^e` and its partial derivatives like `(1 + |x|)^{e−1}`. -/
def RealizeGrowth (e : ℝ) (R : CliffordPolynomial m) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ x, ‖𝔈 (cliffordPolynomialRealize m R x)‖ ≤ C * (1 + ‖x‖) ^ e ∧
    ∀ j, ‖𝔈 (cliffordPolynomialRealize m (polynomialPartialDerivative j R) x)‖ ≤ C * (1 + ‖x‖) ^ (e - 1)

theorem realizeGrowth_of_mem_homogeneous {d : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m d) {e : ℝ} (hde : (d : ℝ) ≤ e) : RealizeGrowth m e P := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_realize_le_of_mem_homogeneous hP
  have hd' : ∀ j, ∃ C, 0 ≤ C ∧ ∀ x, ‖𝔈 (cliffordPolynomialRealize m (polynomialPartialDerivative j P) x)‖ ≤
      C * (1 + ‖x‖) ^ (e - 1) := by
    intro j
    rcases d with _ | d
    · refine ⟨0, le_rfl, fun x => ?_⟩
      have h0 := smoothPartial_realize_of_mem_homogeneous_zero hP j
      rw [smoothPartial_cliffordPolynomialRealize] at h0
      simp [h0]
    · obtain ⟨C, hC, h⟩ := exists_norm_realize_le_of_mem_homogeneous
        (polynomialPartialDerivative_mem_homogeneous j hP)
      refine ⟨C, hC, fun x => (h x).trans ?_⟩
      gcongr
      exact norm_pow_le_one_add_norm_rpow (by push_cast at hde ⊢; linarith) x
  choose C₂ hC₂ h₂ using hd'
  refine ⟨C₁ + ∑ j, C₂ j, add_nonneg hC₁ (Finset.sum_nonneg fun j _ => hC₂ j), fun x => ⟨?_, fun j => ?_⟩⟩
  · refine (h₁ x).trans ?_
    have := norm_pow_le_one_add_norm_rpow hde x
    have hs : 0 ≤ ∑ j, C₂ j := Finset.sum_nonneg fun j _ => hC₂ j
    have hp : 0 ≤ (1 + ‖x‖) ^ e := by have := one_le_one_add_norm x; positivity
    nlinarith
  · refine (h₂ j x).trans ?_
    have hp : 0 ≤ (1 + ‖x‖) ^ (e - 1) := by have := one_le_one_add_norm x; positivity
    have : C₂ j ≤ C₁ + ∑ j, C₂ j :=
      (Finset.single_le_sum (fun i _ => hC₂ i) (Finset.mem_univ j)).trans (le_add_of_nonneg_left hC₁)
    exact mul_le_mul_of_nonneg_right this hp

theorem RealizeGrowth.add {e : ℝ} {R S : CliffordPolynomial m} (hR : RealizeGrowth m e R)
    (hS : RealizeGrowth m e S) : RealizeGrowth m e (R + S) := by
  obtain ⟨C, hC, h⟩ := hR
  obtain ⟨D, hD, h'⟩ := hS
  refine ⟨C + D, by positivity, fun x => ⟨?_, fun j => ?_⟩⟩
  · rw [map_add, Pi.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h x).1 (h' x).1)
  · rw [map_add, map_add, Pi.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ((h x).2 j) ((h' x).2 j))

theorem RealizeGrowth.smul {e : ℝ} {R : CliffordPolynomial m} (hR : RealizeGrowth m e R) (c : ℝ) :
    RealizeGrowth m e (c • R) := by
  obtain ⟨C, hC, h⟩ := hR
  refine ⟨|c| * C, by positivity, fun x => ⟨?_, fun j => ?_⟩⟩
  · rw [map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x).1 (abs_nonneg c)
  · rw [LinearMap.map_smul_of_tower (polynomialPartialDerivative j) c R, map_smul, Pi.smul_apply, map_smul,
      norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h x).2 j) (abs_nonneg c)

theorem realizeGrowth_zero (e : ℝ) : RealizeGrowth m e 0 :=
  ⟨0, le_rfl, fun x => ⟨by simp, fun j => by simp⟩⟩

theorem realizeGrowth_finsetSum {ι : Type*} (s : Finset ι) {e : ℝ} {R : ι → CliffordPolynomial m}
    (h : ∀ i ∈ s, RealizeGrowth m e (R i)) : RealizeGrowth m e (∑ i ∈ s, R i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using realizeGrowth_zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `p(x) P_k(x)` grows like `(1 + |x|)^{d+k}` for `deg p ≤ d`. -/
theorem realizeGrowth_vecPolyAct {k : ℕ} {M : CliffordPolynomial m} (hM : M ∈ homogeneousCliffordSubmodule m k)
    {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) : RealizeGrowth m (d + k) (vecPolyAct p M) := by
  have hsum : vecPolyAct p M = ∑ i ∈ Finset.range (d + 1), vecPolyAct (monomial i (p.coeff i)) M := by
    conv_lhs => rw [p.as_sum_range' (d + 1) (by omega)]
    simp only [vecPolyAct, map_sum, LinearMap.sum_apply]
  rw [hsum]
  refine realizeGrowth_finsetSum _ fun i hi => ?_
  refine realizeGrowth_of_mem_homogeneous (vecPolyAct_mem_homogeneous hM _) ?_
  have := Finset.mem_range.1 hi
  push_cast; linarith [show (i : ℝ) ≤ d by exact_mod_cast (by omega : i ≤ d)]

/-- **The weighted functions**: `(1 + |x|²)^γ R(x)`, `γ ≤ 0`, grow like `(1 + |x|)^{2γ+e}`, their partial
derivatives like `(1 + |x|)^{2γ+e−1}`. -/
theorem norm_gegenbauerWeight_smul_le {γ e : ℝ} (hγ : γ ≤ 0) {R : CliffordPolynomial m}
    (hR : RealizeGrowth m e R) :
    ∃ C, ∀ x, ‖𝔈 (gegenbauerWeight γ x • cliffordPolynomialRealize m R x)‖ ≤ C * (1 + ‖x‖) ^ (2 * γ + e) ∧
      ∀ j, ‖𝔈 (smoothPartial j (fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m R y) x)‖ ≤
        C * (1 + ‖x‖) ^ (2 * γ + e - 1) := by
  obtain ⟨C, hC, h⟩ := hR
  refine ⟨(2 ^ (-γ) + 2 * |γ| * 2 ^ (1 - γ) + 2 ^ (-γ)) * C, fun x => ⟨?_, fun j => ?_⟩⟩
  · have h1 := gegenbauerWeight_le hγ x
    have hpos := gegenbauerWeight_pos γ x
    have hx := one_le_one_add_norm x
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    calc gegenbauerWeight γ x * ‖𝔈 (cliffordPolynomialRealize m R x)‖
        ≤ (2 ^ (-γ) * (1 + ‖x‖) ^ (2 * γ)) * (C * (1 + ‖x‖) ^ e) := by
          gcongr; exact (h x).1
      _ = 2 ^ (-γ) * C * (1 + ‖x‖) ^ (2 * γ + e) := by
          rw [Real.rpow_add (by linarith)]; ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 2 * |γ| * 2 ^ (1 - γ) := by positivity
          have : 0 ≤ (2 : ℝ) ^ (-γ) := by positivity
          linarith
  · have hx := one_le_one_add_norm x
    rw [smoothPartial_gegenbauerWeight_smul γ j
      ((cliffordPolynomialRealize_smooth R).differentiable_cliffordCoordinates x),
      smoothPartial_cliffordPolynomialRealize]
    have h1 := gegenbauerWeight_le (by linarith : γ - 1 ≤ 0) x
    have h2 := gegenbauerWeight_le hγ x
    have hxj : |x j| ≤ 1 + ‖x‖ := (norm_le_pi_norm x j).trans (by linarith)
    rw [map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gegenbauerWeight_pos γ x)]
    have hA : |2 * γ * x j * gegenbauerWeight (γ - 1) x| * ‖𝔈 (cliffordPolynomialRealize m R x)‖ ≤
        2 * |γ| * 2 ^ (1 - γ) * C * (1 + ‖x‖) ^ (2 * γ + e - 1) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (gegenbauerWeight_pos _ x)]
      calc 2 * |γ| * |x j| * gegenbauerWeight (γ - 1) x * ‖𝔈 (cliffordPolynomialRealize m R x)‖
          ≤ 2 * |γ| * (1 + ‖x‖) * (2 ^ (-(γ - 1)) * (1 + ‖x‖) ^ (2 * (γ - 1))) * (C * (1 + ‖x‖) ^ e) := by
            have hR1 := (h x).1
            have := (gegenbauerWeight_pos (γ - 1) x).le
            gcongr
        _ = 2 * |γ| * 2 ^ (1 - γ) * C * ((1 + ‖x‖) ^ (1 : ℝ) * (1 + ‖x‖) ^ (2 * (γ - 1)) * (1 + ‖x‖) ^ e) := by
            rw [Real.rpow_one, show -(γ - 1) = 1 - γ by ring]; ring
        _ = _ := by rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; ring_nf
    have hB : gegenbauerWeight γ x * ‖𝔈 (cliffordPolynomialRealize m (polynomialPartialDerivative j R) x)‖ ≤
        2 ^ (-γ) * C * (1 + ‖x‖) ^ (2 * γ + e - 1) := by
      calc gegenbauerWeight γ x * ‖𝔈 (cliffordPolynomialRealize m (polynomialPartialDerivative j R) x)‖
          ≤ (2 ^ (-γ) * (1 + ‖x‖) ^ (2 * γ)) * (C * (1 + ‖x‖) ^ (e - 1)) := by
            have hR2 := (h x).2 j
            gcongr
        _ = _ := by rw [mul_mul_mul_comm, ← Real.rpow_add (by linarith)]; ring_nf
    have hp : 0 ≤ (1 + ‖x‖) ^ (2 * γ + e - 1) := by positivity
    calc _ ≤ 2 * |γ| * 2 ^ (1 - γ) * C * (1 + ‖x‖) ^ (2 * γ + e - 1) +
          2 ^ (-γ) * C * (1 + ‖x‖) ^ (2 * γ + e - 1) := add_le_add hA hB
      _ ≤ _ := by
          have : 0 ≤ (2 : ℝ) ^ (-γ) * C * (1 + ‖x‖) ^ (2 * γ + e - 1) := by positivity
          nlinarith

theorem cliffordSmooth_gegenbauerWeight_smul_realize (γ : ℝ) (R : CliffordPolynomial m) :
    CliffordSmooth fun y => gegenbauerWeight γ y • cliffordPolynomialRealize m R y := by
  have h1 : ContDiff ℝ ∞ (gegenbauerWeight (m := m) γ) := (contDiff_gegenbauerWeight γ).of_le le_top
  have h2 : CliffordSmooth (cliffordPolynomialRealize m R) := cliffordPolynomialRealize_smooth R
  unfold CliffordSmooth at h2 ⊢
  have e : (fun y => 𝔈 (gegenbauerWeight γ y • cliffordPolynomialRealize m R y)) =
      fun y => gegenbauerWeight γ y • 𝔈 (cliffordPolynomialRealize m R y) := by
    funext y; exact map_smul _ _ _
  rw [e]
  exact h1.smul h2

/-- The conjugate of a realization is smooth, with partial derivatives the conjugates. -/
theorem cliffordSmooth_cliffordConj_realize (R : CliffordPolynomial m) :
    CliffordSmooth fun x => cliffordConj (cliffordPolynomialRealize m R x) := by
  have h := cliffordPolynomialRealize_smooth R
  unfold CliffordSmooth at h ⊢
  have e : (fun x => 𝔈 (cliffordConj (cliffordPolynomialRealize m R x))) =
      fun x => cliffordCoordinateMap cliffordConj (𝔈 (cliffordPolynomialRealize m R x)) := by
    funext x; rw [cliffordCoordinateMap_apply]
  rw [e]
  exact (cliffordCoordinateMap cliffordConj).contDiff.comp h

theorem smoothPartial_cliffordConj_realize (j : Fin m) (R : CliffordPolynomial m) (x : EuclideanPoint m) :
    smoothPartial j (fun y => cliffordConj (cliffordPolynomialRealize m R y)) x =
      cliffordConj (cliffordPolynomialRealize m (polynomialPartialDerivative j R) x) := by
  rw [smoothPartial_comp_linearMap_apply j cliffordConj
    ((cliffordPolynomialRealize_smooth R).differentiable_cliffordCoordinates x),
    smoothPartial_cliffordPolynomialRealize]

/-- `∂^t((1 + |x|²)^β P_k) = (−1)^t (1 + |x|²)^{β−t} G_{t,m,k,β} P_k`. -/
theorem iterate_smoothDirac_gegenbauerWeight_smul {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (β : ℝ) (t : ℕ) :
    smoothDirac^[t] (fun y => gegenbauerWeight β y • cliffordPolynomialRealize m M y) =
      fun y => gegenbauerWeight (β - t) y • cliffordPolynomialRealize m
        ((-1 : ℝ) ^ t • vecPolyAct (gegenbauerVector ((m : ℝ) + 2 * k) β t) M) y := by
  have h := iterate_neg_smoothDirac_gegenbauerWeight_smul hM hmono β t
  rw [CliffordAnalysis.iterate_neg_smoothDirac] at h
  funext y
  have hy := congrFun h y
  simp only [Pi.smul_apply] at hy
  rw [map_smul, Pi.smul_apply, smul_comm, ← hy, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

/-! ## The master identity -/

/-- **The orthogonality behind Propositions 1 and 2** [BDeSS04b, pp. 13–14, 21–23]: for `P₁ ∈ M_{k₁}`,
`P₂ ∈ M_{k₂}`, a real polynomial `p` of degree `≤ d < t` and `d + k₁ + k₂ + 2β − t + m < 0`,
`∫ (p(x) P₁(x))‾ ∂^t((1 + |x|²)^β P₂(x)) dV(x) = 0`. -/
theorem cliffordIntegral_conj_vecPolyAct_mul_iterate_smoothDirac_eq_zero (hm : 0 < m) {k₁ k₂ : ℕ}
    {P₁ P₂ : CliffordPolynomial m} (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) (β : ℝ) :
    ∀ t d : ℕ, d < t → (d : ℝ) + k₁ + k₂ + 2 * β - t + m < 0 → ∀ p : ℝ[X], p.natDegree ≤ d →
      cliffordIntegral (fun x => cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) *
        smoothDirac^[t] (fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P₂ y) x) = 0 := by
  intro t
  induction t with
  | zero => intro d hd; omega
  | succ t ih =>
    intro d hdt hβ p hp
    set H := smoothDirac^[t] (fun y => gegenbauerWeight β y • cliffordPolynomialRealize m P₂ y) with hH
    have hHe := iterate_smoothDirac_gegenbauerWeight_smul hP₂ hP₂m β t
    have hγ : β - t ≤ 0 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have : (0 : ℝ) ≤ k₁ + k₂ := by positivity
      push_cast at hβ
      linarith
    -- the bounds of the integration by parts
    have hRH := (realizeGrowth_vecPolyAct hP₂ (p := gegenbauerVector ((m : ℝ) + 2 * k₂) β t)
      (natDegree_gegenbauerVector_le _ β t)).smul ((-1 : ℝ) ^ t)
    obtain ⟨C₁, hC₁⟩ := norm_gegenbauerWeight_smul_le hγ hRH
    obtain ⟨C₂, hC₂0, hC₂⟩ := realizeGrowth_vecPolyAct hP₁ hp
    obtain ⟨Cc, hCc0, hCc⟩ := exists_norm_cliffordConj_le (m := m)
    set Cmax := max C₁ (Cc * C₂) with hCmax
    have hA : CliffordSmooth fun x => cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) x) :=
      cliffordSmooth_cliffordConj_realize _
    have hHs : CliffordSmooth H := by
      rw [hH, hHe]
      exact cliffordSmooth_gegenbauerWeight_smul_realize _ _
    have hibp := cliffordIntegral_mul_smoothDirac_eq_neg hm hA hHs (a := d + k₁) (b := 2 * (β - t) + (t + k₂))
      (C := Cmax) (by push_cast at hβ ⊢; linarith)
      (fun x => (hCc _).trans ((mul_le_mul_of_nonneg_left ((hC₂ x).1) hCc0).trans (by
        rw [← mul_assoc]; gcongr; exact le_max_right _ _)))
      (fun j x => by
        rw [smoothPartial_cliffordConj_realize]
        exact (hCc _).trans ((mul_le_mul_of_nonneg_left ((hC₂ x).2 j) hCc0).trans (by
          rw [← mul_assoc]; gcongr; exact le_max_right _ _)))
      (fun x => by
        rw [hH, hHe]; exact ((hC₁ x).1).trans (by gcongr; exact le_max_left _ _))
      (fun j x => by
        rw [hH, hHe]
        exact ((hC₁ x).2 j).trans (by gcongr; exact le_max_left _ _))
    rw [Function.iterate_succ_apply', ← hH, hibp, neg_eq_zero]
    -- `(p P₁)‾ ∂ = −(D p P₁)‾`
    have hright : ∀ x, smoothRightDirac (fun y => cliffordConj (cliffordPolynomialRealize m (vecPolyAct p P₁) y)) x =
        -cliffordConj (cliffordPolynomialRealize m (vecPolyAct (vectorDirac ((m : ℝ) + 2 * k₁) p) P₁) x) := fun x => by
      rw [smoothRightDirac_cliffordConj ((cliffordPolynomialRealize_smooth _).differentiable_cliffordCoordinates x),
        smoothDirac_cliffordPolynomialRealize, polynomialDirac_vecPolyAct hP₁ hP₁m]
    simp only [hright, neg_mul]
    rw [show (fun x => -(cliffordConj (cliffordPolynomialRealize m
        (vecPolyAct (vectorDirac ((m : ℝ) + 2 * k₁) p) P₁) x) * H x)) =
        fun x => (-1 : ℝ) • (cliffordConj (cliffordPolynomialRealize m
          (vecPolyAct (vectorDirac ((m : ℝ) + 2 * k₁) p) P₁) x) * H x) from funext fun x => by simp]
    rw [cliffordIntegral_real_smul]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · -- `p` is constant, `D p = 0`
      have hp0 : p.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, vectorDirac_C]
      simp [vecPolyAct, cliffordIntegral]
    · have hD : (vectorDirac ((m : ℝ) + 2 * k₁) p).natDegree ≤ d - 1 := by
        refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
        rw [coeff_vectorDirac, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, neg_zero]
      rw [ih (d - 1) (by omega) (by rw [Nat.cast_sub hd]; push_cast at hβ ⊢; linarith) _ hD, smul_zero]

/-! ## Propositions 1 and 2, the wavelets, their moments -/

theorem realize_vecPolyAct_one (p : ℝ[X]) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (vecPolyAct p (CliffordPolynomial.ofClifford 1)) x = Polynomial.aeval (ιₘ x) p := by
  rw [cliffordPolynomialRealize_vecPolyAct, cliffordPolynomialRealize_ofClifford_one, mul_one]

theorem cliffordGegenbauerVec_zero_eq (α : ℝ) (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordGegenbauerVec m 0 α ℓ x =
      cliffordPolynomialRealize m (vecPolyAct (gegenbauerVector ((m : ℝ) + 2 * (0 : ℕ)) α ℓ)
        (CliffordPolynomial.ofClifford 1)) x := by
  rw [realize_vecPolyAct_one]; rfl

/-- `∂^t((1 + |x|²)^β P_k)(x) = (−1)^t (1 + |x|²)^{β−t} G_{t,m,k,β}(x) P_k(x)`, pointwise. -/
theorem iterate_smoothDirac_gegenbauerWeight_smul_apply {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (β : ℝ) (t : ℕ)
    (x : EuclideanPoint m) :
    smoothDirac^[t] (fun y => gegenbauerWeight β y • cliffordPolynomialRealize m M y) x =
      ((-1 : ℝ) ^ t * gegenbauerWeight (β - t) x) • (cliffordGegenbauerVec m k β t x * cliffordPolynomialRealize m M x) := by
  rw [iterate_smoothDirac_gegenbauerWeight_smul hM hmono]
  dsimp only
  rw [map_smul, Pi.smul_apply, cliffordPolynomialRealize_vecPolyAct_gegenbauer, smul_smul, mul_comm]

variable (m) in
/-- **The generalized Clifford–Gegenbauer wavelet** [BDeSS04b, §5.2]
`ψ_{t,m,k,α}(x) = (1 + |x|²)^α G_{t,m,k,α+t}(x) P_k(x)`; with `P = 1`, `k = 0` the radial `ψ_{t,m,α}` of §3.2. -/
def cliffordGegenbauerWavelet (P : CliffordPolynomial m) (k t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  gegenbauerWeight α x • (cliffordGegenbauerVec m k (α + t) t x * cliffordPolynomialRealize m P x)

/-- **`ψ_{t,m,k,α} = (−1)^t ∂^t((1 + |x|²)^{α+t} P_k)`** [BDeSS04b, pp. 14, 23]. -/
theorem cliffordGegenbauerWavelet_eq {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (t : ℕ) (α : ℝ)
    (x : EuclideanPoint m) :
    cliffordGegenbauerWavelet m M k t α x =
      (-1 : ℝ) ^ t • smoothDirac^[t] (fun y => gegenbauerWeight (α + t) y • cliffordPolynomialRealize m M y) x := by
  rw [iterate_smoothDirac_gegenbauerWeight_smul_apply hM hmono, smul_smul, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul, add_sub_cancel_right]
  rfl

theorem cliffordConj_ι_pow (x : EuclideanPoint m) (j : ℕ) :
    cliffordConj (ιₘ x ^ j) = (-1 : ℝ) ^ j • ιₘ x ^ j := by
  induction j with
  | zero => simp [cliffordConj_one]
  | succ j ih =>
    rw [pow_succ, cliffordConj_mul, ih, cliffordConj_ι, neg_mul, mul_smul_comm, ← pow_succ', pow_succ]
    module

/-- The master identity for `p = X^j`, `P₁ = 1`: `∫ xʲ ∂^t((1 + |x|²)^β P_k) = 0` for `j < t`,
`j + k + 2β − t + m < 0`. -/
theorem cliffordIntegral_ι_pow_mul_iterate_smoothDirac_eq_zero (hm : 0 < m) {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) {j t : ℕ} (hjt : j < t)
    {β : ℝ} (hβ : (j : ℝ) + k + 2 * β - t + m < 0) :
    cliffordIntegral (fun x => ιₘ x ^ j *
      smoothDirac^[t] (fun y => gegenbauerWeight β y • cliffordPolynomialRealize m M y) x) = 0 := by
  have h := cliffordIntegral_conj_vecPolyAct_mul_iterate_smoothDirac_eq_zero hm
    ofClifford_one_mem_homogeneousCliffordSubmodule polynomialMonogenic_ofClifford_one hM hmono β t j hjt
    (by push_cast; linarith) (X ^ j) (by simp)
  have hc : ∀ x : EuclideanPoint m, cliffordConj (cliffordPolynomialRealize m
      (vecPolyAct (X ^ j) (CliffordPolynomial.ofClifford 1)) x) = (-1 : ℝ) ^ j • ιₘ x ^ j := fun x => by
    rw [realize_vecPolyAct_one, map_pow, aeval_X, cliffordConj_ι_pow]
  simp only [hc, smul_mul_assoc] at h
  rw [cliffordIntegral_real_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))

/-- **The vanishing moments** [BDeSS04b, pp. 15, 23]: `∫ xʲ ψ_{t,m,k,α}(x) dV(x) = 0` for
`0 ≤ j < −m − t − 2α − k` and `j < t`. -/
theorem cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet (hm : 0 < m) {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) {j t : ℕ} (hjt : j < t)
    {α : ℝ} (hj : (j : ℝ) < -m - t - 2 * α - k) :
    cliffordIntegral (fun x => ιₘ x ^ j * cliffordGegenbauerWavelet m M k t α x) = 0 := by
  simp only [cliffordGegenbauerWavelet_eq hM hmono, mul_smul_comm]
  rw [cliffordIntegral_real_smul, cliffordIntegral_ι_pow_mul_iterate_smoothDirac_eq_zero hm hM hmono hjt
    (by linarith), smul_zero]

/-- **Zero momentum** [BDeSS04b, pp. 14, 23]: `∫ ψ_{t,m,k,α} = 0` for `0 < t < (−2α − m + 1 − k)/2`. -/
theorem cliffordIntegral_cliffordGegenbauerWavelet (hm : 0 < m) {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) {t : ℕ} (ht : 0 < t)
    {α : ℝ} (htα : (t : ℝ) < (-2 * α - m + 1 - k) / 2) :
    cliffordIntegral (cliffordGegenbauerWavelet m M k t α) = 0 := by
  have h := cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm hM hmono ht (j := 0) (α := α)
    (by have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        push_cast; linarith)
  simpa using h

/-- **Proposition 2** [BDeSS04b, p. 21]: for `ℓ < t` and `2t < −2α − m + 1 − k₁ − k₂`,
`∫ (1 + |x|²)^α P̄_{k₁}(x) Ḡ_{ℓ,m,k₁,α+ℓ}(x) G_{t,m,k₂,α+t}(x) P_{k₂}(x) dV(x) = 0`. -/
theorem cliffordIntegral_gegenbauer_orthogonal (hm : 0 < m) {k₁ k₂ : ℕ} {P₁ P₂ : CliffordPolynomial m}
    (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) {ℓ t : ℕ} (hℓt : ℓ < t)
    {α : ℝ} (hα : 2 * (t : ℝ) < -2 * α - m + 1 - k₁ - k₂) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordPolynomialRealize m P₁ x) *
      cliffordConj (cliffordGegenbauerVec m k₁ (α + ℓ) ℓ x) *
        (cliffordGegenbauerVec m k₂ (α + t) t x * cliffordPolynomialRealize m P₂ x))) = 0 := by
  have h := cliffordIntegral_conj_vecPolyAct_mul_iterate_smoothDirac_eq_zero hm hP₁ hP₁m hP₂ hP₂m (α + t) t ℓ
    hℓt (by have : (ℓ : ℝ) + 1 ≤ t := by exact_mod_cast hℓt
            linarith) (gegenbauerVector ((m : ℝ) + 2 * k₁) (α + ℓ) ℓ) (natDegree_gegenbauerVector_le _ _ _)
  have he : ∀ x, cliffordConj (cliffordPolynomialRealize m
      (vecPolyAct (gegenbauerVector ((m : ℝ) + 2 * k₁) (α + ℓ) ℓ) P₁) x) *
      smoothDirac^[t] (fun y => gegenbauerWeight (α + t) y • cliffordPolynomialRealize m P₂ y) x =
        (-1 : ℝ) ^ t • (gegenbauerWeight α x • (cliffordConj (cliffordPolynomialRealize m P₁ x) *
          cliffordConj (cliffordGegenbauerVec m k₁ (α + ℓ) ℓ x) *
            (cliffordGegenbauerVec m k₂ (α + t) t x * cliffordPolynomialRealize m P₂ x))) := fun x => by
    rw [cliffordPolynomialRealize_vecPolyAct_gegenbauer, cliffordConj_mul,
      iterate_smoothDirac_gegenbauerWeight_smul_apply hP₂ hP₂m, add_sub_cancel_right, mul_smul_comm, smul_smul]
  simp only [he] at h
  rw [cliffordIntegral_real_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))

/-- The proof of Proposition 2 [BDeSS04b, p. 21]: `∫ (1 + |x|²)^α P̄_{k₁}(x) x^ℓ G_{t,m,k₂,α+t}(x) P_{k₂}(x) dV(x) = 0`
for `ℓ < t` and `2t < −2α − m + 1 − k₁ − k₂`. -/
theorem cliffordIntegral_conj_mul_ι_pow_mul_gegenbauer (hm : 0 < m) {k₁ k₂ : ℕ} {P₁ P₂ : CliffordPolynomial m}
    (hP₁ : P₁ ∈ homogeneousCliffordSubmodule m k₁) (hP₁m : PolynomialMonogenic P₁)
    (hP₂ : P₂ ∈ homogeneousCliffordSubmodule m k₂) (hP₂m : PolynomialMonogenic P₂) {ℓ t : ℕ} (hℓt : ℓ < t)
    {α : ℝ} (hα : 2 * (t : ℝ) < -2 * α - m + 1 - k₁ - k₂) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordPolynomialRealize m P₁ x) * ιₘ x ^ ℓ *
        (cliffordGegenbauerVec m k₂ (α + t) t x * cliffordPolynomialRealize m P₂ x))) = 0 := by
  have h := cliffordIntegral_conj_vecPolyAct_mul_iterate_smoothDirac_eq_zero hm hP₁ hP₁m hP₂ hP₂m (α + t) t ℓ
    hℓt (by have : (ℓ : ℝ) + 1 ≤ t := by exact_mod_cast hℓt
            linarith) (X ^ ℓ) (by simp)
  have he : ∀ x, cliffordConj (cliffordPolynomialRealize m (vecPolyAct (X ^ ℓ) P₁) x) *
      smoothDirac^[t] (fun y => gegenbauerWeight (α + t) y • cliffordPolynomialRealize m P₂ y) x =
        ((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ t) • (gegenbauerWeight α x • (cliffordConj (cliffordPolynomialRealize m P₁ x) *
          ιₘ x ^ ℓ * (cliffordGegenbauerVec m k₂ (α + t) t x * cliffordPolynomialRealize m P₂ x))) := fun x => by
    rw [cliffordPolynomialRealize_vecPolyAct, map_pow, aeval_X, cliffordConj_mul, cliffordConj_ι_pow,
      iterate_smoothDirac_gegenbauerWeight_smul_apply hP₂ hP₂m, add_sub_cancel_right, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_smul, smul_smul]
    ring_nf
  simp only [he] at h
  rw [cliffordIntegral_real_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))

/-! ## Outer spherical monogenics -/

/-- **The outer spherical monogenics** [BDeSS04b, p. 11]: for `P_k ∈ M⁺_ℓ(k)`, `Q_k(x) = x P_k(x)/|x|^{2k+m}` is
a left outer spherical monogenic of order `k`: monogenic on `ℝᵐ ∖ {0}` and homogeneous of degree `−(k + m − 1)`. -/
theorem isOuterSphericalMonogenic_ι_mul_realize {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) :
    IsOuterSphericalMonogenic k fun y => (euclideanNorm y ^ (2 * k + m))⁻¹ • (ιₘ y * cliffordPolynomialRealize m P y) := by
  have h := isOuterSphericalMonogenic_smoothInversion ((mem_homogeneousMonogenicSubmodule P).2 ⟨hP, hPm⟩)
  have he : (fun y => (euclideanNorm y ^ (2 * k + m))⁻¹ • (ιₘ y * cliffordPolynomialRealize m P y)) =
      smoothInversion (cliffordPolynomialRealize m P) :=
    funext fun y => by rw [smoothInversion_realize_eq hP, add_comm m]
  rw [he]
  exact h

/-- `x P_k(x)/|x|^{2k+m} = ω P_k(ω)/r^{k+m−1}` [BDeSS04b, p. 11], `x = rω ≠ 0`, `m ≥ 1`. -/
theorem ι_mul_realize_div_eq_sphere (hm : 1 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {x : EuclideanPoint m} (hx : x ≠ 0) :
    (euclideanNorm x ^ (2 * k + m))⁻¹ • (ιₘ x * cliffordPolynomialRealize m P x) =
      (euclideanNorm x ^ (k + m - 1))⁻¹ • (ιₘ ((euclideanNorm x)⁻¹ • x) *
        cliffordPolynomialRealize m P ((euclideanNorm x)⁻¹ • x)) := by
  have hr := euclideanNorm_pos_of_ne_zero hx
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_smul]
  congr 1
  have h1 : euclideanNorm x ^ (2 * k + m) = euclideanNorm x ^ (k + m - 1) * euclideanNorm x ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, inv_pow, pow_succ]
  field_simp

/-- **Proposition 1** [BDeSS04b, p. 13]: for `ℓ < t` and `2t < −2α − m + 1`,
`∫ Ḡ_{ℓ,m,α+ℓ}(x) G_{t,m,α+t}(x) (1 + |x|²)^α dV(x) = 0`. -/
theorem cliffordIntegral_gegenbauerRadial_orthogonal (hm : 0 < m) {ℓ t : ℕ} (hℓt : ℓ < t) {α : ℝ}
    (hα : 2 * (t : ℝ) < -2 * α - m + 1) :
    cliffordIntegral (fun x => gegenbauerWeight α x • (cliffordConj (cliffordGegenbauerVec m 0 (α + ℓ) ℓ x) *
      cliffordGegenbauerVec m 0 (α + t) t x)) = 0 := by
  have h := cliffordIntegral_gegenbauer_orthogonal hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one hℓt (α := α) (by push_cast; linarith)
  simpa [cliffordPolynomialRealize_ofClifford_one, cliffordConj_one] using h

/-- The proof of Proposition 1 [BDeSS04b, p. 14]: `∫ x^ℓ G_{t,m,α+t}(x) (1 + |x|²)^α dV(x) = 0` for
`ℓ < t` and `2t < −2α − m + 1`. -/
theorem cliffordIntegral_ι_pow_mul_gegenbauerRadial (hm : 0 < m) {ℓ t : ℕ} (hℓt : ℓ < t) {α : ℝ}
    (hα : 2 * (t : ℝ) < -2 * α - m + 1) :
    cliffordIntegral (fun x => ιₘ x ^ ℓ * (gegenbauerWeight α x • cliffordGegenbauerVec m 0 (α + t) t x)) = 0 := by
  have h := cliffordIntegral_ι_pow_mul_cliffordGegenbauerWavelet hm ofClifford_one_mem_homogeneousCliffordSubmodule
    polynomialMonogenic_ofClifford_one hℓt (α := α) (by
      have : (ℓ : ℝ) + 1 ≤ t := by exact_mod_cast hℓt
      push_cast; linarith)
  simpa [cliffordGegenbauerWavelet, cliffordPolynomialRealize_ofClifford_one] using h

/-- **The wavelets are alternatively scalar or vector valued** [BDeSS04b, p. 14]: `ψ_{t,m,α}(x)` is a real
multiple of `1` for even `t` and of `x` for odd `t`. -/
theorem cliffordGegenbauerWavelet_radial_parity (t : ℕ) (α : ℝ) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordGegenbauerWavelet m (CliffordPolynomial.ofClifford 1) 0 t α x =
      c • (if Even t then 1 else ιₘ x) := by
  set G := gegenbauerVector ((m : ℝ) + 2 * (0 : ℕ)) (α + t) t with hG
  have hsum : Polynomial.aeval (ιₘ x) G = ∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i • ιₘ x ^ i := by
    conv_lhs => rw [G.as_sum_range]
    simp [map_sum, aeval_monomial, Algebra.smul_def]
  have hpow : ∀ i : ℕ, ιₘ x ^ (2 * i) = (-euclideanNormSq x) ^ i • (1 : EuclideanCliffordAlgebra m) := by
    intro i; rw [pow_mul, pow_two, ι_mul_ι_self, _root_.smul_pow, one_pow]
  rcases Nat.even_or_odd t with ht | ht
  · refine ⟨gegenbauerWeight α x * ∑ i ∈ Finset.range (G.natDegree + 1),
      if Even i then G.coeff i * (-euclideanNormSq x) ^ (i / 2) else 0, ?_⟩
    simp only [ht, ite_true, cliffordGegenbauerWavelet, cliffordPolynomialRealize_ofClifford_one, mul_one,
      cliffordGegenbauerVec, ← hG, hsum, mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · obtain ⟨r, rfl⟩ := hi
      rw [show r + r = 2 * r by ring, hpow, smul_smul, Nat.mul_div_cancel_left r two_pos]
    · rw [coeff_gegenbauerVector_parity _ _ (Odd.add_even (Nat.not_even_iff_odd.1 hi) ht), zero_smul,
        zero_smul]
  · refine ⟨gegenbauerWeight α x * ∑ i ∈ Finset.range (G.natDegree + 1),
      if Even i then 0 else G.coeff i * (-euclideanNormSq x) ^ (i / 2), ?_⟩
    simp only [Nat.not_even_iff_odd.2 ht, ite_false, cliffordGegenbauerWavelet,
      cliffordPolynomialRealize_ofClifford_one, mul_one, cliffordGegenbauerVec, ← hG, hsum, mul_smul,
      Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [coeff_gegenbauerVector_parity _ _ (Even.add_odd hi ht), zero_smul, zero_smul]
    · obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.1 hi
      rw [pow_succ, hpow, smul_mul_assoc, one_mul, smul_smul, show (2 * r + 1) / 2 = r by omega]

end CliffordAnalysis
