/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularDomains
public import CliffordAnalysis.FunctionTheory.CK.CKBochnerMartinelliFormula
public import ClassicalAnalysis.Sphere.RadialMonomialDerivatives
public import CliffordAnalysis.Polyaxial.Block.BlockFueterMultisetTaylor

/-!
# Paravectors, the derivatives of the Cauchy kernel and Cauchy's estimates

[BPdom, §2.1], for the CK operator on `ℝ^{n+1}` and `|·|₀ = ‖CliffordSelf.ofCl ·‖`
(`|a|₀² = 2ⁿ ∑_A a_A²`):

* **paravectors act by similitudes**: `|p b|₀ = |b p|₀ = |p| |b|₀` for `p = v₀ + ∑ vᵢ₊₁ eᵢ`
  (`norm_ofCl_ckParavectorPoint_mul`, `norm_ofCl_mul_ckParavectorPoint`), from `p̄ p = p p̄ = |p|²` and
  the cyclicity of the scalar part; `|1|₀ = 2^{n/2}`;
* **[BPdom, Lemma 2.3]**: the derivatives `X_{(l)}(x) = ∂_{x_{l₁}} ⋯ ∂_{x_{l_r}} E(x)` of the Cauchy
  kernel `E(x) = x̄/(ω_{n+1} |x|^{n+1})` are paravectors of length at most
  `C(n, r)/(ω_{n+1}) |x|^{−n−r}` (`exists_ckPartialWord_ckFundamentalSolution_eq`), hence
  `|X_{(l)}(x)|₀ ≤ 2^{n/2} C(n, r)/ω_{n+1} |x|^{−n−r}`
  (`norm_ofCl_ckPartialWord_ckFundamentalSolution_le`): `ofCl ∘ E` is a sum of terms
  `x^α |x|^{−(n+1)} c` (`ofCl_ckFundamentalSolution_eq_radialTermSum`) and the coefficient-sum
  induction of `ClassicalAnalysis/Sphere/RadialMonomialDerivatives.lean` gives `C(n, r)`;
* **Cauchy's estimates**: for `g` left monogenic near `B̄(c, R)` with `|g|₀ ≤ B` on the sphere,
  `|∂_w g(c)|₀ ≤ C(n, r) R^{−r} B` (`norm_ofCl_ckPartialWord_le_of_ckPointDirac`), differentiating
  Cauchy's integral formula under the integral (`fderiv_ckBallFlux_kernel_sub`, read off the
  vector model through `θ`) and bounding `|∂_w E(Rω) ω g|₀` by Lemma 2.3; for right monogenic `g`
  by reversion (`norm_ofCl_ckPartialWord_le_of_ckPointRightDirac`);
* **[BPdom, Lemma 2.1, Remark 2.2]**: the basic polynomials `V_{(l)_r}`, `(l)_r` a multiset of
  `{1, …, m}` (`ckFueterBasic`), satisfy `|V_{(l)_r}(x)|₀ ≤ 2^{n/2} ‖x‖ʳ/(ν₁! ⋯ ν_m!)`, each
  ordered product of the paravectors `ξ_l` having `|·|₀ = 2^{n/2} ∏ (x₀² + x_l²)^{1/2}` and the
  distinguishable permutations numbering `r!/(ν₁! ⋯ ν_m!)` (`symWordCount_mul_symFactorial`);
  `∑_{(l)_r} r!/(ν₁! ⋯ ν_m!) = mʳ`, the words grouped by their multisets.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## `|·|₀` and paravectors -/

/-- `ofCl` as a linear equivalence. -/
def ckOfClLE (n : ℕ) : EuclideanCliffordAlgebra n ≃ₗ[ℝ] CliffordSelf n :=
  show EuclideanCliffordAlgebra n ≃ₗ[ℝ] CliffordSelf n from LinearEquiv.refl ℝ _

theorem ckOfClLE_apply (a : EuclideanCliffordAlgebra n) :
    ckOfClLE n a = CliffordSelf.ofCl a := rfl

/-- `|a|₀² = 2ⁿ [a ā]₀`. -/
theorem sq_norm_ofCl_eq_scalar (a : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl a‖ ^ 2 = 2 ^ n * cliffordScalarCoord n (a * cliffordConj a) := by
  rw [← real_inner_self_eq_norm_sq, inner_cliffordSelf]
  rfl

theorem cliffordConj_ckParavectorPoint (v : EuclideanPoint (n + 1)) :
    cliffordConj (ckParavectorPoint v) = ckParavectorConjLinear n v := by
  rw [cliffordConj_apply, ckParavectorPoint, ckParavectorConjLinear_apply, map_add,
    CliffordAlgebra.involute_ι, AlgHom.commutes, map_add, map_neg, CliffordAlgebra.reverse_ι,
    CliffordAlgebra.reverse.commutes, sub_eq_add_neg]

/-- The conjugate point `(v₀, −v')`. -/
def ckConjPoint (v : EuclideanPoint (n + 1)) : EuclideanPoint (n + 1) :=
  Fin.cons (v 0) (-Fin.tail v)

theorem ckParavectorPoint_ckConjPoint (v : EuclideanPoint (n + 1)) :
    ckParavectorPoint (ckConjPoint v) = ckParavectorConjLinear n v := by
  rw [ckParavectorPoint, ckParavectorConjLinear_apply, ckConjPoint, Fin.cons_zero, Fin.tail_cons,
    map_neg, sub_eq_add_neg]

theorem euclideanNorm_ckConjPoint (v : EuclideanPoint (n + 1)) :
    euclideanNorm (ckConjPoint v) = euclideanNorm v := by
  simp only [euclideanNorm, euclideanNormSq, ckConjPoint, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Pi.neg_apply, neg_sq, Fin.tail]

theorem cliffordScalarCoord_mul_algebraMap (a : EuclideanCliffordAlgebra n) (c : ℝ) :
    cliffordScalarCoord n (a * algebraMap ℝ _ c) = c * cliffordScalarCoord n a := by
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, smul_eq_mul]

/-- **`|p b|₀ = |p| |b|₀`** for a paravector `p`. -/
theorem norm_ofCl_ckParavectorPoint_mul (v : EuclideanPoint (n + 1))
    (b : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl (ckParavectorPoint v * b)‖ = euclideanNorm v * ‖CliffordSelf.ofCl b‖ := by
  have h0 : 0 ≤ euclideanNorm v * ‖CliffordSelf.ofCl b‖ :=
    mul_nonneg (euclideanNorm_nonneg v) (norm_nonneg _)
  refine (pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [mul_pow, sq_norm_ofCl_eq_scalar, sq_norm_ofCl_eq_scalar, sq_euclideanNorm, cliffordConj_mul,
    cliffordConj_ckParavectorPoint]
  have key : cliffordScalarCoord n (ckParavectorPoint v * b *
      (cliffordConj b * ckParavectorConjLinear n v)) =
      euclideanNormSq v * cliffordScalarCoord n (b * cliffordConj b) := by
    rw [show ckParavectorPoint v * b * (cliffordConj b * ckParavectorConjLinear n v) =
      ckParavectorPoint v * (b * cliffordConj b * ckParavectorConjLinear n v) by
        simp only [mul_assoc], cliffordScalarCoord_mul_comm,
      show b * cliffordConj b * ckParavectorConjLinear n v * ckParavectorPoint v =
        b * cliffordConj b * (ckParavectorConjLinear n v * ckParavectorPoint v) by
        simp only [mul_assoc], ckParavectorConjLinear_mul_ckParavectorPoint, cliffordScalarCoord_mul_algebraMap]
  rw [key]
  ring

/-- **`|b p|₀ = |p| |b|₀`** for a paravector `p`. -/
theorem norm_ofCl_mul_ckParavectorPoint (v : EuclideanPoint (n + 1))
    (b : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl (b * ckParavectorPoint v)‖ = euclideanNorm v * ‖CliffordSelf.ofCl b‖ := by
  have h0 : 0 ≤ euclideanNorm v * ‖CliffordSelf.ofCl b‖ :=
    mul_nonneg (euclideanNorm_nonneg v) (norm_nonneg _)
  refine (pow_left_inj₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
  rw [mul_pow, sq_norm_ofCl_eq_scalar, sq_norm_ofCl_eq_scalar, sq_euclideanNorm, cliffordConj_mul,
    cliffordConj_ckParavectorPoint]
  have key : cliffordScalarCoord n (b * ckParavectorPoint v *
      (ckParavectorConjLinear n v * cliffordConj b)) =
      euclideanNormSq v * cliffordScalarCoord n (b * cliffordConj b) := by
    rw [show b * ckParavectorPoint v * (ckParavectorConjLinear n v * cliffordConj b) =
      b * (ckParavectorPoint v * ckParavectorConjLinear n v) * cliffordConj b by
        simp only [mul_assoc], ckParavectorPoint_mul_ckParavectorConjLinear,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, map_smul,
      smul_eq_mul]
  rw [key]
  ring

/-- `|1|₀ = 2^{n/2}`. -/
theorem norm_ofCl_one : ‖CliffordSelf.ofCl (1 : EuclideanCliffordAlgebra n)‖ =
    (2 : ℝ) ^ ((n : ℝ) / 2) := by
  have h : ‖CliffordSelf.ofCl (1 : EuclideanCliffordAlgebra n)‖ ^ 2 = 2 ^ n := by
    have hc : cliffordConj (1 : EuclideanCliffordAlgebra n) = 1 := by
      simp [cliffordConj_apply]
    rw [sq_norm_ofCl_eq_scalar, hc, mul_one]
    rw [cliffordScalarCoord_one, mul_one]
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- `|p|₀ = 2^{n/2} |p|` for a paravector `p`. -/
theorem norm_ofCl_ckParavectorPoint (v : EuclideanPoint (n + 1)) :
    ‖CliffordSelf.ofCl (ckParavectorPoint v)‖ = (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanNorm v := by
  have h := norm_ofCl_ckParavectorPoint_mul v 1
  rw [mul_one, norm_ofCl_one] at h
  rw [h, mul_comm]

/-- **The paravectors** in `CliffordSelf n`. -/
def ckParavectorSelf (n : ℕ) : Submodule ℝ (CliffordSelf n) :=
  LinearMap.range ((ckOfClLE n).toLinearMap ∘ₗ ckParavectorPointLinear n)

theorem mem_ckParavectorSelf {a : CliffordSelf n} :
    a ∈ ckParavectorSelf n ↔ ∃ v, CliffordSelf.ofCl (ckParavectorPoint v) = a := by
  simp [ckParavectorSelf, ckOfClLE_apply, ckParavectorPointLinear_apply]

/-! ## The Cauchy kernel as a sum of radial terms -/

/-- **`E(x) = x̄ |x|^{−(n+1)}/ω_{n+1}`**. -/
theorem ckFundamentalSolution_eq_smul (x : EuclideanPoint (n + 1)) :
    ckFundamentalSolution n x = (((sphereMeasure (n + 1)).real univ)⁻¹ *
      euclideanNormSq x ^ (-((n + 1 : ℕ) : ℝ) / 2)) • ckParavectorConjLinear n x := by
  apply ckToVector_injective
  rw [ckToVector_ckFundamentalSolution, map_smul]
  have hconj : ckParavectorConjLinear n x = ckParavectorConj ((x 0, Fin.tail x) : ℝ × _) := rfl
  rw [hconj, ckToVector_ckParavectorConj]
  have hx : (ckPointEquiv n).symm ((x 0, Fin.tail x) : ℝ × _) = x := by
    rw [ckPointEquiv_symm_apply]; exact Fin.cons_self_tail x
  rw [hx, cauchyKernel]
  simp only [cauchyKernelCoeff]
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) x =
      ∑ j, x j • CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector j) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (x j) : EuclideanPoint (n + 1)) = x j • standardBasisVector j by
      ext k; simp [standardBasisVector, Pi.single_apply], map_smul]
  rw [hι, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_neg, smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring

/-- The terms of `E`: `(eᵢ, ω_{n+1}⁻¹ ēᵢ)`, `ē₀ = 1`, `ēᵢ₊₁ = −eᵢ`. -/
def ckKernelTerms (n : ℕ) : List ((Fin (n + 1) → ℕ) × CliffordSelf n) :=
  (List.finRange (n + 1)).map fun i => ((Pi.single i 1 : Fin (n + 1) → ℕ),
    ((sphereMeasure (n + 1)).real univ)⁻¹ •
      CliffordSelf.ofCl (ckParavectorConjLinear n (standardBasisVector i)))

theorem ofCl_ckFundamentalSolution_eq_radialTermSum (x : EuclideanPoint (n + 1)) :
    CliffordSelf.ofCl (ckFundamentalSolution n x) = radialTermSum (ckKernelTerms n) (n + 1) x := by
  rw [ckFundamentalSolution_eq_smul, radialTermSum, ckKernelTerms, List.map_map,
    ← Fin.sum_univ_def]
  simp only [Function.comp_def, prodPow_pi_single, smul_smul]
  have hc : ckParavectorConjLinear n x = ∑ i, x i • ckParavectorConjLinear n (standardBasisVector i) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (x i) : EuclideanPoint (n + 1)) = x i • standardBasisVector i by
      ext k; simp [standardBasisVector, Pi.single_apply], map_smul]
  rw [hc, ← ckOfClLE_apply, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_smul, ckOfClLE_apply]
  congr 1
  push_cast
  ring

theorem ckKernelTerms_degree :
    ∀ t ∈ ckKernelTerms n, t.2 ≠ 0 → ∑ i, t.1 i = 0 + 1 := by
  intro t ht _
  simp only [ckKernelTerms, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨i, rfl⟩ := ht
  simp

theorem ckKernelTerms_mem : ∀ t ∈ ckKernelTerms n, t.2 ∈ ckParavectorSelf n := by
  intro t ht
  simp only [ckKernelTerms, List.mem_map, List.mem_finRange, true_and] at ht
  obtain ⟨i, rfl⟩ := ht
  exact (ckParavectorSelf n).smul_mem _ (mem_ckParavectorSelf.2
    ⟨ckConjPoint (standardBasisVector i), by rw [ckParavectorPoint_ckConjPoint]⟩)

theorem radialTermNorm_ckKernelTerms :
    radialTermNorm (ckKernelTerms n) =
      ((n : ℝ) + 1) * (((sphereMeasure (n + 1)).real univ)⁻¹ * (2 : ℝ) ^ ((n : ℝ) / 2)) := by
  rw [radialTermNorm, ckKernelTerms, List.map_map, ← Fin.sum_univ_def]
  simp only [Function.comp_def, norm_smul, ← ckParavectorPoint_ckConjPoint,
    norm_ofCl_ckParavectorPoint, euclideanNorm_ckConjPoint, euclideanNorm_standardBasisVector,
    mul_one, Real.norm_eq_abs, abs_inv, abs_of_nonneg measureReal_nonneg]
  simp

/-! ## Lemma 2.3 -/

/-- `|·|₀` of a partial derivative is the derivative of `ofCl ∘ g`. -/
def ckCoordToSelfEquiv (n : ℕ) : EuclideanCliffordCoordinates n ≃L[ℝ] CliffordSelf n :=
  LinearEquiv.toContinuousLinearEquiv
    (show EuclideanCliffordCoordinates n ≃ₗ[ℝ] CliffordSelf n from (𝔈 n).symm)

theorem ckCoordToSelfEquiv_apply (a : EuclideanCliffordAlgebra n) :
    ckCoordToSelfEquiv n (𝔈 n a) = CliffordSelf.ofCl a := by
  change CliffordSelf.ofCl ((𝔈 n).symm (𝔈 n a)) = CliffordSelf.ofCl a
  rw [LinearEquiv.symm_apply_apply]

theorem ofCl_ckPartial (j : Fin (n + 1)) (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) :
    CliffordSelf.ofCl (ckPartial j g x) =
      fderiv ℝ (fun y => CliffordSelf.ofCl (g y)) x (standardBasisVector j) := by
  have hfun : (fun y => CliffordSelf.ofCl (g y)) = ckCoordToSelfEquiv n ∘ fun y => 𝔈 n (g y) :=
    funext fun y => (ckCoordToSelfEquiv_apply (g y)).symm
  rw [hfun, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← coords_ckPartial, ckCoordToSelfEquiv_apply]

/-- **`ofCl ∘ ∂_w g = ∂_w (ofCl ∘ g)`**. -/
theorem ofCl_ckPartialWord {r : ℕ} (w : Fin r → Fin (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (x : EuclideanPoint (n + 1)) :
    CliffordSelf.ofCl (ckPartialWord w g x) = partialWord w (fun y => CliffordSelf.ofCl (g y)) x := by
  induction r generalizing g x with
  | zero => rfl
  | succ r ih =>
    change CliffordSelf.ofCl (ckPartialWord (Fin.tail w) (ckPartial (w 0) g) x) =
      partialWord (Fin.tail w) (fun y => fderiv ℝ (fun y => CliffordSelf.ofCl (g y)) y
        (standardBasisVector (w 0))) x
    rw [ih]
    congr 1
    funext y
    exact ofCl_ckPartial (w 0) g y

/-- **[BPdom, Lemma 2.3], the paravector form**: for `x ≠ 0` and any word `w` of length `r`,
`∂_w E(x)` is a paravector of length at most `C(n, r)/ω_{n+1} |x|^{−n−r}`. -/
theorem exists_ckPartialWord_ckFundamentalSolution_eq {r : ℕ} (w : Fin r → Fin (n + 1))
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ∃ v, ckPartialWord w (ckFundamentalSolution n) x = ckParavectorPoint v ∧
      euclideanNorm v ≤ ((sphereMeasure (n + 1)).real univ)⁻¹ * kernelDerivConstant n r *
        (euclideanNorm x ^ (n + r))⁻¹ := by
  have hrep : CliffordSelf.ofCl (ckPartialWord w (ckFundamentalSolution n) x) =
      radialTermSum (radialTermStepWord (n + 1) w (ckKernelTerms n)) (n + 1 + 2 * r) x := by
    rw [ofCl_ckPartialWord, show (fun y => CliffordSelf.ofCl (ckFundamentalSolution n y)) =
      radialTermSum (ckKernelTerms n) (n + 1) from
        funext ofCl_ckFundamentalSolution_eq_radialTermSum, partialWord_radialTermSum _ w _ hx]
  have hmem : CliffordSelf.ofCl (ckPartialWord w (ckFundamentalSolution n) x) ∈
      ckParavectorSelf n := by
    rw [hrep]
    exact radialTermSum_mem (radialTermStepWord_mem _ w ckKernelTerms_mem) _ x
  obtain ⟨v, hv⟩ := mem_ckParavectorSelf.1 hmem
  refine ⟨v, hv.symm, ?_⟩
  have hdeg := radialTermStepWord_degree (n + 1) w (ckKernelTerms_degree (n := n))
  have hbound := norm_radialTermSum_le (show 0 + 1 + r ≤ n + 1 + 2 * r by omega) hdeg hx
  have hN : radialTermNorm (radialTermStepWord (n + 1) w (ckKernelTerms n)) ≤
      (∏ k ∈ Finset.range r, (((n : ℝ) + 3) * (((0 + k : ℕ) : ℝ) + 1) + ((n : ℝ) - 1))) *
        radialTermNorm (ckKernelTerms n) :=
    radialTermNorm_radialTermStepWord_le n (r₀ := 0) w (ckKernelTerms_degree (n := n))
  rw [← hrep, ← hv, norm_ofCl_ckParavectorPoint,
    show n + 1 + 2 * r - (0 + 1 + r) = n + r by omega] at hbound
  rw [radialTermNorm_ckKernelTerms] at hN
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hC : (∏ k ∈ Finset.range r, (((n : ℝ) + 3) * (((0 + k : ℕ) : ℝ) + 1) + ((n : ℝ) - 1))) *
      ((n : ℝ) + 1) = kernelDerivConstant n r := by
    rw [kernelDerivConstant, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    simp
  have hX : 0 ≤ (euclideanNorm x ^ (n + r))⁻¹ := by
    have := euclideanNorm_nonneg x; positivity
  have key := hbound.trans (mul_le_mul_of_nonneg_right hN hX)
  rw [← mul_le_mul_iff_of_pos_left h2]
  calc (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanNorm v ≤ _ := key
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (((sphereMeasure (n + 1)).real univ)⁻¹ *
          kernelDerivConstant n r * (euclideanNorm x ^ (n + r))⁻¹) := by
        rw [← hC]; ring

/-- **[BPdom, Lemma 2.3], p. 4**: the derivatives `X_{(l)_r}(x) = ∂_{x_{(l)_r}} E_m(x)` of the
Cauchy kernel satisfy `|X_{(l)_r}(x)|₀ ≤ (2^{n/2}/ω_{m+1}) C(m, r) |x|^{−m−r}`, here `m = n`,
`(l)_r ∈ {1, …, m}^r`. -/
theorem norm_ofCl_ckPartialWord_ckFundamentalSolution_le {r : ℕ} (l : Fin r → Fin n)
    {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ‖CliffordSelf.ofCl (ckPartialWord (Fin.succ ∘ l) (ckFundamentalSolution n) x)‖ ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) / (sphereMeasure (n + 1)).real univ * kernelDerivConstant n r *
        (euclideanNorm x ^ (n + r))⁻¹ := by
  obtain ⟨v, hv, hle⟩ := exists_ckPartialWord_ckFundamentalSolution_eq (Fin.succ ∘ l) hx
  rw [hv, norm_ofCl_ckParavectorPoint]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  calc (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanNorm v ≤ (2 : ℝ) ^ ((n : ℝ) / 2) *
      (((sphereMeasure (n + 1)).real univ)⁻¹ * kernelDerivConstant n r *
        (euclideanNorm x ^ (n + r))⁻¹) := mul_le_mul_of_nonneg_left hle h2
    _ = _ := by ring

/-! ## Derivatives under the Cauchy integral, Cauchy's estimates -/

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- `∂ⱼ(−K) = −∂ⱼ K`, for any `K`. -/
theorem ckPartial_neg (j : Fin (n + 1)) (K : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckPartial j (fun z => -K z) = fun z => -ckPartial j K z := by
  funext z
  simp only [ckPartial, map_neg]
  rw [fderiv_fun_neg, neg_apply, map_neg]

theorem ckPartialWord_neg {r : ℕ} (w : Fin r → Fin (n + 1))
    (K : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckPartialWord w (fun z => -K z) = fun z => -ckPartialWord w K z := by
  induction r generalizing K with
  | zero => rfl
  | succ r ih =>
    change ckPartialWord (Fin.tail w) (ckPartial (w 0) fun z => -K z) = _
    rw [ckPartial_neg, ih]
    rfl

theorem ckPartialWord_reverse {r : ℕ} (w : Fin r → Fin (n + 1))
    (K : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckPartialWord w (fun z => rev (K z)) = fun z => rev (ckPartialWord w K z) := by
  induction r generalizing K with
  | zero => rfl
  | succ r ih =>
    change ckPartialWord (Fin.tail w) (ckPartial (w 0) fun z => rev (K z)) = _
    rw [show ckPartial (w 0) (fun z => rev (K z)) = fun z => rev (ckPartial (w 0) K z) from
      funext fun z => ckPartial_reverse (w 0) K z, ih]
    rfl

theorem ckBallFlux_neg_left (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckBallFlux c R (fun y => -g y) f = -ckBallFlux c R g f := by
  simp only [ckBallFlux, neg_mul, map_neg, smul_neg]
  exact integral_neg _

/-- **Differentiation under the CK Cauchy integral**: for `K` smooth off the origin and `x₀` off
the sphere, `∂ⱼ ∫_{|y−c|=R} K(y − x) dσ_y g(y) = −∫_{|y−c|=R} ∂ⱼK(y − x) dσ_y g(y)`; read off the
vector model through `θ` (`ckCoordinateMap_ckBallFlux`, `fderiv_ballFluxMul_kernel_sub_of_ne`). -/
theorem fderiv_ckBallFlux_kernel_sub {c x₀ : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    (hx₀ : euclideanNorm (x₀ - c) ≠ R) {K g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hK : ContDiffOn ℝ ∞ (fun z => 𝔈 n (K z)) {0}ᶜ)
    (hg : ContinuousOn (fun y => 𝔈 n (g y)) {y | euclideanNorm (y - c) = R}) (j : Fin (n + 1)) :
    DifferentiableAt ℝ (fun x => ckBallFlux c R (fun y => K (y - x)) g) x₀ ∧
      fderiv ℝ (fun x => ckBallFlux c R (fun y => K (y - x)) g) x₀ (standardBasisVector j) =
        -ckBallFlux c R (fun y => ckPartial j K (y - x₀)) g := by
  set θ := ckCoordinateMap (ckVectorAlgHom n).toLinearMap with hθ
  have hθinj : Function.Injective θ := ckVectorAlgHom_coordinateMap_injective
  have hfc : ∀ {F : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n}
      {x : EuclideanPoint (n + 1)}, DifferentiableAt ℝ F x →
        fderiv ℝ (θ ∘ F) x = θ.comp (fderiv ℝ F x) := fun hF =>
    (θ.hasFDerivAt.comp _ hF.hasFDerivAt).fderiv
  have hK' : ContDiffOn ℝ ∞ (cliffordCoordinates fun z => ckVectorAlgHom n (K z)) {0}ᶜ := by
    have : cliffordCoordinates (fun z => ckVectorAlgHom n (K z)) = θ ∘ fun z => 𝔈 n (K z) := by
      funext z; simp [hθ, cliffordCoordinates_apply]
    rw [this]; exact θ.contDiff.comp_contDiffOn hK
  have hg' : ContinuousOn (cliffordCoordinates fun y => ckToVector n (g y))
      {y | euclideanNorm (y - c) = R} := by
    have : cliffordCoordinates (fun y => ckToVector n (g y)) =
        ckCoordinateMap (ckToVector n) ∘ fun y => 𝔈 n (g y) := by
      funext y; simp [cliffordCoordinates_apply]
    rw [this]; exact (ckCoordinateMap (ckToVector n)).continuous.comp_continuousOn hg
  have H := hasFDerivAt_ballFluxMul_kernel_sub_of_ne hR hx₀ hK' hg'
  have hflux : ∀ x, θ (ckBallFlux c R (fun y => K (y - x)) g) =
      ballFluxMul c R (fun y => ckVectorAlgHom n (K (y - x))) fun y => ckToVector n (g y) :=
    fun x => ckCoordinateMap_ckBallFlux c R _ g
  obtain ⟨P, hP⟩ := θ.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hθinj)
  set P' := LinearMap.toContinuousLinearMap P
  have hPθ : ∀ a, P' (θ a) = a := fun a => LinearMap.congr_fun hP a
  have hΨ : (fun x => ckBallFlux c R (fun y => K (y - x)) g) =
      fun x => P' (ballFluxMul c R (fun y => ckVectorAlgHom n (K (y - x)))
        fun y => ckToVector n (g y)) := funext fun x => by rw [← hflux, hPθ]
  have hdiff : DifferentiableAt ℝ (fun x => ckBallFlux c R (fun y => K (y - x)) g) x₀ := by
    rw [hΨ]; exact P'.differentiableAt.comp x₀ H.differentiableAt
  refine ⟨hdiff, hθinj ?_⟩
  have hcomp : θ (fderiv ℝ (fun x => ckBallFlux c R (fun y => K (y - x)) g) x₀
      (standardBasisVector j)) = fderiv ℝ (fun x => ballFluxMul c R
        (fun y => ckVectorAlgHom n (K (y - x))) fun y => ckToVector n (g y)) x₀
          (standardBasisVector j) := by
    rw [show (fun x => ballFluxMul c R (fun y => ckVectorAlgHom n (K (y - x)))
      fun y => ckToVector n (g y)) = θ ∘ fun x => ckBallFlux c R (fun y => K (y - x)) g from
        funext fun x => (hflux x).symm, hfc hdiff]
    rfl
  rw [hcomp, fderiv_ballFluxMul_kernel_sub_of_ne hR hx₀ hK' hg', map_neg,
    ckCoordinateMap_ckBallFlux]
  congr 1
  refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
  have hne : c + R • 𝔢 u - x₀ ≠ 0 := fun h => by
    have h1 := euclideanNorm_sphere_point (c := c) hR u
    rw [sub_eq_zero.1 h] at h1
    exact hx₀ h1
  have hd : DifferentiableAt ℝ (fun z => 𝔈 n (K z)) (c + R • 𝔢 u - x₀) :=
    (hK.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)
  apply (𝔈 (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply]
  have : cliffordCoordinates (fun z => ckVectorAlgHom n (K z)) = θ ∘ fun z => 𝔈 n (K z) := by
    funext z; simp [hθ, cliffordCoordinates_apply]
  rw [this, hfc hd, ContinuousLinearMap.comp_apply, ← coords_ckPartial, hθ,
    ckCoordinateMap_apply]
  rfl

/-- **Cauchy's integral formula** for `g` left monogenic near the closed ball. -/
theorem ckCoords_eq_ckBallFlux_of_ckPointDirac {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) U) (hD : EqOn (ckPointDirac g) 0 U) :
    𝔈 n (g x) = ckBallFlux c R (fun y => ckFundamentalSolution n (y - x)) g := by
  rw [ckCoords_eq_ckBallFlux_sub hx hU hsub hg]
  have h0 : ∫ y in euclideanBall c R,
      𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac g y) = 0 := by
    rw [setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0) fun y hy => by
      simp [hD (hsub (euclideanBall_subset_euclideanClosedBall c R hy))]]
    simp
  rw [h0, sub_zero]

/-- The iterated partials of a Cauchy integral:
`∂_w ∫ K(y − x) dσ_y g(y) = (−1)ʳ ∫ ∂_w K(y − x) dσ_y g(y)` in the open ball. -/
theorem ckCoords_ckPartialWord_eq_ckBallFlux {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContinuousOn (fun y => 𝔈 n (g y)) {y | euclideanNorm (y - c) = R}) {r : ℕ}
    (w : Fin r → Fin (n + 1)) : ∀ {K G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ ∞ (fun z => 𝔈 n (K z)) {0}ᶜ →
      (∀ x ∈ euclideanBall c R, 𝔈 n (G x) = ckBallFlux c R (fun y => K (y - x)) g) →
      ∀ x ∈ euclideanBall c R, 𝔈 n (ckPartialWord w G x) =
        ((-1 : ℝ) ^ r) • ckBallFlux c R (fun y => ckPartialWord w K (y - x)) g := by
  induction r with
  | zero =>
    intro K G _ hG x hx
    rw [pow_zero, one_smul]
    exact hG x hx
  | succ r ih =>
    intro K G hK hG x hx
    have hball : IsOpen (euclideanBall c R) := isOpen_euclideanBall c R
    set K' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
      fun z => -ckPartial (w 0) K z with hK'def
    have hK' : ContDiffOn ℝ ∞ (fun z => 𝔈 n (K' z)) {0}ᶜ := by
      simp only [hK'def, map_neg]
      exact (contDiffOn_coords_ckPartial isOpen_compl_singleton hK (w 0)).neg
    have hG' : ∀ x ∈ euclideanBall c R, 𝔈 n (ckPartial (w 0) G x) =
        ckBallFlux c R (fun y => K' (y - x)) g := by
      intro x hx
      have hne : euclideanNorm (x - c) ≠ R := (show euclideanNorm (x - c) < R from hx).ne
      have hev : (fun y => 𝔈 n (G y)) =ᶠ[𝓝 x]
          fun y => ckBallFlux c R (fun z => K (z - y)) g :=
        Filter.eventuallyEq_of_mem (hball.mem_nhds hx) hG
      rw [coords_ckPartial, hev.fderiv_eq, (fderiv_ckBallFlux_kernel_sub hR hne hK hg (w 0)).2,
        hK'def, ckBallFlux_neg_left]
    have := ih (Fin.tail w) hK' hG' x hx
    change 𝔈 n (ckPartialWord (Fin.tail w) (ckPartial (w 0) G) x) = _
    rw [this, hK'def, ckPartialWord_neg, ckBallFlux_neg_left, pow_succ, mul_neg_one, neg_smul,
      ← smul_neg]
    rfl

/-- `|𝔢 u| = 1` on the unit sphere. -/
theorem euclideanNorm_euclideanSpaceEquiv_unitSphere (u : unitSphere (n + 1)) :
    euclideanNorm (𝔢 u) = 1 := by
  have h := euclideanNorm_sphere_point (c := (0 : EuclideanPoint (n + 1))) zero_le_one u
  simpa using h

/-- **Cauchy's estimate**: for `g` left monogenic near `B̄(c, R)`, `R > 0`, with `|g|₀ ≤ B` on the
sphere, `|∂_w g(c)|₀ ≤ C(n, r) R^{−r} B` for every word `w` of length `r`: the derivative of
Cauchy's integral formula and Lemma 2.3. -/
theorem norm_ofCl_ckPartialWord_le_of_ckPointDirac {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) U) (hD : EqOn (ckPointDirac g) 0 U) {B : ℝ}
    (hB : ∀ y, euclideanNorm (y - c) = R → ‖CliffordSelf.ofCl (g y)‖ ≤ B) {r : ℕ}
    (w : Fin r → Fin (n + 1)) :
    ‖CliffordSelf.ofCl (ckPartialWord w g c)‖ ≤ kernelDerivConstant n r * (R ^ r)⁻¹ * B := by
  have hsph : {y | euclideanNorm (y - c) = R} ⊆ U := fun y hy => hsub (le_of_eq hy)
  have hgc : ContinuousOn (fun y => 𝔈 n (g y)) {y | euclideanNorm (y - c) = R} :=
    hg.continuousOn.mono hsph
  have hE : ContDiffOn ℝ ∞ (fun z => 𝔈 n (ckFundamentalSolution n z)) {0}ᶜ := fun z hz =>
    (contDiffAt_ckFundamentalSolution hz).contDiffWithinAt
  have hc : c ∈ euclideanBall c R := by
    show euclideanNorm (c - c) < R
    rw [sub_self]; simpa [euclideanNorm, euclideanNormSq] using hR
  have hrep := ckCoords_ckPartialWord_eq_ckBallFlux hR.le hgc w hE
    (fun x hx => ckCoords_eq_ckBallFlux_of_ckPointDirac hx hU hsub hg hD) c hc
  set ωs := (sphereMeasure (n + 1)).real univ with hω
  have hω0 : 0 < ωs := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hofCl : CliffordSelf.ofCl (ckPartialWord w g c) =
      ((-1 : ℝ) ^ r) • ∫ u, R ^ n • CliffordSelf.ofCl (ckPartialWord w (ckFundamentalSolution n)
        (c + R • 𝔢 u - c) * ckParavectorPoint (𝔢 u) * g (c + R • 𝔢 u))
          ∂sphereMeasure (n + 1) := by
    rw [← ckCoordToSelfEquiv_apply, hrep, map_smul, ckBallFlux,
      ← (ckCoordToSelfEquiv n).integral_comp_comm]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [map_smul, ckCoordToSelfEquiv_apply]
  have hbound : ∀ u : unitSphere (n + 1),
      ‖R ^ n • CliffordSelf.ofCl (ckPartialWord w (ckFundamentalSolution n)
        (c + R • 𝔢 u - c) * ckParavectorPoint (𝔢 u) * g (c + R • 𝔢 u))‖ ≤
        R ^ n * (ωs⁻¹ * kernelDerivConstant n r * (R ^ (n + r))⁻¹) * B := by
    intro u
    have hnorm : euclideanNorm (c + R • 𝔢 u - c) = R := euclideanNorm_sphere_point hR.le u
    have hne : c + R • 𝔢 u - c ≠ 0 := fun h => by
      rw [h] at hnorm; simp [euclideanNorm, euclideanNormSq] at hnorm; linarith
    obtain ⟨v, hv, hvle⟩ := exists_ckPartialWord_ckFundamentalSolution_eq (n := n) w hne
    rw [hnorm] at hvle
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
      norm_ofCl_ckParavectorPoint_mul, norm_ofCl_ckParavectorPoint_mul,
      euclideanNorm_euclideanSpaceEquiv_unitSphere, one_mul]
    have hB' := hB _ (euclideanNorm_sphere_point hR.le u)
    have hgn := norm_nonneg (CliffordSelf.ofCl (g (c + R • 𝔢 u)))
    rw [← hω] at hvle
    have hC := (kernelDerivConstant_pos n r).le
    have hK0 : 0 ≤ ωs⁻¹ * kernelDerivConstant n r * (R ^ (n + r))⁻¹ := by positivity
    rw [mul_assoc (R ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hvle hB' hgn hK0) (by positivity)
  rw [hofCl, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [← hω, pow_add]
  field_simp

/-- **Cauchy's estimate for right monogenic functions**, by reversion. -/
theorem norm_ofCl_ckPartialWord_le_of_ckPointRightDirac {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun y => 𝔈 n (g y)) U) (hD : EqOn (ckPointRightDirac g) 0 U) {B : ℝ}
    (hB : ∀ y, euclideanNorm (y - c) = R → ‖CliffordSelf.ofCl (g y)‖ ≤ B) {r : ℕ}
    (w : Fin r → Fin (n + 1)) :
    ‖CliffordSelf.ofCl (ckPartialWord w g c)‖ ≤ kernelDerivConstant n r * (R ^ r)⁻¹ * B := by
  have hD' : EqOn (ckPointDirac fun z => rev (g z)) 0 U := fun y hy => by
    have h := hD hy
    rw [ckPointRightDirac_eq_reverse, Pi.zero_apply] at h
    have h' := congrArg rev h
    rwa [CliffordAlgebra.reverse_reverse, map_zero] at h'
  have h := norm_ofCl_ckPartialWord_le_of_ckPointDirac hR hU hsub (contDiffOn_reverse hg) hD'
    (fun y hy => by rw [norm_ofCl_reverse]; exact hB y hy) w
  rwa [ckPartialWord_reverse, norm_ofCl_reverse] at h

/-! ## Lemma 2.1 and Remark 2.2: the basic polynomials -/

/-- `ξ_l(x) = x_l e₀ − x₀ e_l` as the paravector of `(x_l, −x₀ e_l)`. -/
def ckFueterZPoint (l : Fin n) (x : EuclideanPoint (n + 1)) : EuclideanPoint (n + 1) :=
  Fin.cons (x l.succ) (-(x 0) • standardBasisVector l)

theorem ckParavectorPoint_ckFueterZPoint (l : Fin n) (x : EuclideanPoint (n + 1)) :
    ckParavectorPoint (ckFueterZPoint l x) = ckFueterZ l x := by
  rw [ckParavectorPoint, ckFueterZPoint, Fin.cons_zero, Fin.tail_cons, map_smul, ckFueterZ,
    Algebra.algebraMap_eq_smul_one, neg_smul, sub_eq_add_neg]

theorem euclideanNorm_ckFueterZPoint (l : Fin n) (x : EuclideanPoint (n + 1)) :
    euclideanNorm (ckFueterZPoint l x) = Real.sqrt (x 0 ^ 2 + x l.succ ^ 2) := by
  classical
  rw [euclideanNorm, euclideanNormSq, Fin.sum_univ_succ]
  congr 1
  simp only [ckFueterZPoint, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
    standardBasisVector, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [hk]) (by simp)]
  simp only [ite_true]
  ring

/-- **`‖x‖ = sup_{i = 1, …, m} (x₀² + xᵢ²)^{1/2}`** [BPdom, Lemma 2.1, p. 4]. -/
def ckFueterSupNorm (x : EuclideanPoint (n + 1)) : ℝ :=
  ⨆ i : Fin n, Real.sqrt (x 0 ^ 2 + x i.succ ^ 2)

theorem le_ckFueterSupNorm (x : EuclideanPoint (n + 1)) (i : Fin n) :
    Real.sqrt (x 0 ^ 2 + x i.succ ^ 2) ≤ ckFueterSupNorm x :=
  le_ciSup (f := fun i : Fin n => Real.sqrt (x 0 ^ 2 + x i.succ ^ 2))
    (Set.finite_range _).bddAbove i

theorem ckFueterSupNorm_nonneg (x : EuclideanPoint (n + 1)) : 0 ≤ ckFueterSupNorm x :=
  Real.iSup_nonneg fun _ => Real.sqrt_nonneg _

theorem ckFueterSupNorm_le_euclideanNorm (x : EuclideanPoint (n + 1)) :
    ckFueterSupNorm x ≤ euclideanNorm x := by
  refine Real.iSup_le (fun i => Real.sqrt_le_sqrt ?_) (euclideanNorm_nonneg x)
  rw [euclideanNormSq, Fin.sum_univ_succ]
  have := Finset.single_le_sum (f := fun k : Fin n => x k.succ ^ 2) (fun k _ => sq_nonneg _)
    (Finset.mem_univ i)
  linarith

/-- `|ξ_{s₁} ⋯ ξ_{s_d}|₀ = 2^{n/2} ∏ (x₀² + x_{sᵢ}²)^{1/2}`. -/
theorem norm_ofCl_ckFueterProduct {d : ℕ} (s : Fin d → Fin n) (x : EuclideanPoint (n + 1)) :
    ‖CliffordSelf.ofCl (ckFueterProduct s x)‖ =
      (∏ i, Real.sqrt (x 0 ^ 2 + x (s i).succ ^ 2)) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  induction d with
  | zero => simp [ckFueterProduct, norm_ofCl_one]
  | succ d ih =>
    rw [← Fin.cons_self_tail s, ckFueterProduct_cons, ← ckParavectorPoint_ckFueterZPoint,
      norm_ofCl_ckParavectorPoint_mul, ih, euclideanNorm_ckFueterZPoint, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

theorem norm_ofCl_ckFueterProduct_le {d : ℕ} (s : Fin d → Fin n) (x : EuclideanPoint (n + 1)) :
    ‖CliffordSelf.ofCl (ckFueterProduct s x)‖ ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * ckFueterSupNorm x ^ d := by
  rw [norm_ofCl_ckFueterProduct, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (∏ i, Real.sqrt (x 0 ^ 2 + x (s i).succ ^ 2)) ≤ ∏ _i : Fin d, ckFueterSupNorm x :=
        Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _)
          fun i _ => le_ckFueterSupNorm x (s i)
    _ = ckFueterSupNorm x ^ d := by simp

/-- **The basic polynomials** `V_{(l)_r}(x) = (1/r!) ∑_{π(l)_r} ξ_{l₁} ⋯ ξ_{l_r}` [BPdom, §1.2, p. 3]:
`(l)_r` a combination of `r` elements of `{1, …, m}` with repetitions (a multiset `α`), the sum
over its distinguishable permutations (the words with multiset `α`), `ξ_l = x_l e₀ − x₀ e_l`. -/
def ckFueterBasic {r : ℕ} (α : Sym (Fin n) r) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ((r.factorial : ℕ) : ℝ)⁻¹ • ∑ w ∈ Finset.univ.filter (fun w : Fin r → Fin n => symOfWord w = α),
    ckFueterProduct w x

/-- **[BPdom, Lemma 2.1], p. 4**: `|V_{(l)_r}(x)|₀ ≤ 2^{n/2} ‖x‖ʳ/(ν₁! ⋯ ν_m!) ≤
2^{n/2} |x|ʳ/(ν₁! ⋯ ν_m!)`, `‖x‖ = sup_{i=1,…,m} (x₀² + xᵢ²)^{1/2}`, `νᵢ` the number of times `i`
appears in `(l)_r` (`ν₁! ⋯ ν_m! = symFactorial α`). -/
theorem norm_ofCl_ckFueterBasic_le {r : ℕ} (α : Sym (Fin n) r) (x : EuclideanPoint (n + 1)) :
    ‖CliffordSelf.ofCl (ckFueterBasic α x)‖ ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) * ckFueterSupNorm x ^ r / symFactorial α ∧
      (2 : ℝ) ^ ((n : ℝ) / 2) * ckFueterSupNorm x ^ r / symFactorial α ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanNorm x ^ r / symFactorial α := by
  have hν : (0 : ℝ) < symFactorial α := by
    have : 0 < symFactorial α := Finset.prod_pos fun i _ => Nat.factorial_pos _
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · set S := Finset.univ.filter (fun w : Fin r → Fin n => symOfWord w = α)
    have hcard : (S.card : ℝ) * symFactorial α = r.factorial := by
      exact_mod_cast symWordCount_mul_symFactorial α
    rw [ckFueterBasic, ← ckOfClLE_apply, map_smul, map_sum, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    calc ((r.factorial : ℕ) : ℝ)⁻¹ * ‖∑ w ∈ S, ckOfClLE n (ckFueterProduct w x)‖
        ≤ ((r.factorial : ℕ) : ℝ)⁻¹ *
          ∑ _w ∈ S, (2 : ℝ) ^ ((n : ℝ) / 2) * ckFueterSupNorm x ^ r := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
          rw [ckOfClLE_apply]
          exact norm_ofCl_ckFueterProduct_le w x
      _ = _ := by
          have hS : (S.card : ℝ) ≠ 0 := by
            intro h
            rw [h, zero_mul] at hcard
            exact (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)) hcard.symm
          rw [Finset.sum_const, nsmul_eq_mul, ← hcard]
          field_simp
  · gcongr
    · exact ckFueterSupNorm_nonneg x
    · exact ckFueterSupNorm_le_euclideanNorm x

/-- **`∑_{(l)_r} r!/(ν₁! ⋯ ν_m!) = mʳ`** [BPdom, Remark 2.2, p. 4], the sum over the combinations
`(l)_r` of `r` elements of `{1, …, m}` with repetitions: the words, grouped by their multisets. -/
theorem sum_factorial_div_symFactorial (r : ℕ) :
    ∑ α : Sym (Fin n) r, ((r.factorial : ℕ) : ℝ) / symFactorial α = (n : ℝ) ^ r := by
  classical
  have hterm : ∀ α : Sym (Fin n) r, ((r.factorial : ℕ) : ℝ) / symFactorial α =
      ((Finset.univ.filter fun w : Fin r → Fin n => symOfWord w = α).card : ℝ) := by
    intro α
    have : 0 < symFactorial α := Finset.prod_pos fun i _ => Nat.factorial_pos _
    rw [div_eq_iff (by exact_mod_cast this.ne')]
    exact_mod_cast (symWordCount_mul_symFactorial α).symm
  rw [Finset.sum_congr rfl fun α _ => hterm α]
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r → Fin n)))
    (t := (Finset.univ : Finset (Sym (Fin n) r))) (f := symOfWord) (fun w _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hpart
  exact_mod_cast hpart.symm

/-- **[BPdom, Remark 2.2], p. 4**: `∑_{(l)_r} |V_{(l)_r}(x)|₀ ≤ 2^{n/2} (m|x|)ʳ/r!`. -/
theorem sum_norm_ofCl_ckFueterBasic_le (r : ℕ) (x : EuclideanPoint (n + 1)) :
    ∑ α : Sym (Fin n) r, ‖CliffordSelf.ofCl (ckFueterBasic α x)‖ ≤
      (2 : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) * euclideanNorm x) ^ r / r.factorial := by
  calc ∑ α : Sym (Fin n) r, ‖CliffordSelf.ofCl (ckFueterBasic α x)‖
      ≤ ∑ α : Sym (Fin n) r, (2 : ℝ) ^ ((n : ℝ) / 2) * euclideanNorm x ^ r / r.factorial *
            (((r.factorial : ℕ) : ℝ) / symFactorial α) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine ((norm_ofCl_ckFueterBasic_le α x).1.trans (norm_ofCl_ckFueterBasic_le α x).2).trans
          (le_of_eq ?_)
        have : ((r.factorial : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
    _ = _ := by
        rw [← Finset.mul_sum, sum_factorial_div_symFactorial, mul_pow]
        ring

end CliffordAnalysis
