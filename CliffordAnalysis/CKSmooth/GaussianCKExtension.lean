/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CKSmooth.AnalyticCKExtension
import CliffordAnalysis.CK.ProductExpansion
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The CK extensions of the Gaussians `e^{±λ²xⱼ²}` and their CK product

[BDS82, 15.1, pp. 115–116]. The real functions `e^{c xⱼ²}`, `c = ±λ²`, are analytic on `ℝⁿ`;
their CK extensions are written `exp(c zⱼ²)`, `zⱼ = xⱼ − x₀ eⱼ` the Fueter variables, with the
Taylor expansion

`exp(c zⱼ²) = ∑ₖ (cᵏ/k!) zⱼ^{2k}`   (`ckGaussianFactor`, `hasSum_ckGaussianFactor`),

and their CK product, the CK extension of `∏ⱼ e^{c xⱼ²} = e^{c|x|²}`, expands as

`∏^⊙ⱼ exp(c zⱼ²) = ∑ₖ (cᵏ/k!) (z₁² + ⋯ + zₙ²)^{k⊙}`   (`ckGaussian`, `hasSum_ckGaussian`).

Here `zⱼ^{2k}` is the ambient power, which is also the CK power `zⱼ^{⊙2k} = CK(xⱼ^{2k})`
(`ckFueterVariable_pow_eq_ckFueterMonomial`), and `F^{k⊙}` is the repeated CK product
(`ckProductPow`, `CK/Product.lean`).

* **The CK powers of the sum of squares.** `(z₁^{⊙2} + ⋯ + zₙ^{⊙2})^{k⊙} = CK(|x|^{2k})`
  (`ckProductPow_ckSquareSum_eq_ckExtension`), and by the multinomial theorem
  `(cᵏ/k!) (∑ⱼ zⱼ^{⊙2})^{k⊙} = ∑_{|β| = k} ∏ⱼ (c^{βⱼ}/βⱼ!) · z₁^{⊙2β₁} ⊙ ⋯ ⊙ zₙ^{⊙2βₙ}`
  (`smul_ckProductPow_ckSquareSum`): the degree-`2k` part of the CK product of the Taylor
  expansions of the factors, the identity of 15.1 term by term.
* **Convergence and monogenicity.** With `K = ckFueterConst n` the bound
  `|V_α(x₀, x)| ≤ (K ‖(x₀, x)‖)^{|α|}` of [BDS82, 14.2] (`CKSmooth/AnalyticCKExtension.lean`)
  gives `|zⱼ^{2k}| ≤ (K² ‖(x₀, x)‖²)ᵏ |1|` and `|(∑ zⱼ^{⊙2})^{k⊙}| ≤ (n K² ‖(x₀, x)‖²)ᵏ |1|` in
  coordinates, so both series converge on `ℝ^{n+1}`, locally uniformly, and are monogenic there
  (`smoothCKMonogenicOnNhd_ckGaussianFactor`, `smoothCKMonogenicOnNhd_ckGaussian`, Weierstrass'
  theorem), for every real `c` and `n ≥ 1`.
* **Restrictions.** `exp(c zⱼ²) = e^{c xⱼ²}` and `∏^⊙ⱼ exp(c zⱼ²) = e^{c|x|²} = ∏ⱼ e^{c xⱼ²}` on
  `x₀ = 0` (`ckGaussianFactor_zero_fst`, `ckGaussian_zero_fst`, `ckGaussian_zero_fst_eq_prod`).
  So `ckGaussian c` is the CK product of the `ckGaussianFactor c j` in the sense of
  [BDS82, 14.11]: the monogenic function whose restriction is the product of theirs; it is the
  only one (`eq_ckGaussian_of_zero_fst`), and so is each factor (`eq_ckGaussianFactor_of_zero_fst`).

The source's `λ ∈ ℝ₀` and sign `±` are the real `c = ±λ²` here, which may be any real number
(`c = 0` included). The library's CK product is defined on polynomials only (`ckProduct`); for the
entire functions of 15.1 the product is taken in the sense of its definition [BDS82, 14.11], the
CK extension of the product of the restrictions, and the identity
`∏^⊙ⱼ exp(c zⱼ²) = ∑ₖ (cᵏ/k!) (∑ zⱼ²)^{k⊙}` holds term by term in the CK powers; the infinite CK
product of the series is not formed. The remark that the function generalizes `e^{±λ²z²}`,
`z ∈ ℂ`, and the right extensions are `Hardy/ElementaryFunctionsComplements.lean`. The CK extension of `e^{−|x|²/2} M` for an inner spherical monogenic
`M` is in `CKSmooth/HermiteGenerating.lean` [DSS92, III.2.5].

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology
open scoped BigOperators

namespace CliffordAnalysis

/-! ## CK powers and the sum of squares -/

/-- **The CK power** `F^{k⊙} = F ⊙ ⋯ ⊙ F` (`k` factors), `F^{0⊙} = 1` [BDS82, 15.1, p. 116]. -/
def ckProductPow {n : ℕ} (F : CKPolynomial n) : ℕ → CKPolynomial n
  | 0 => ckProductOne n
  | k + 1 => ckProduct (ckProductPow F k) F

/-- `CK(f)^{k⊙} = CK(fᵏ)`. -/
theorem ckProductPow_ckExtension {n : ℕ} (f : CliffordPolynomial n) (k : ℕ) :
    ckProductPow (ckExtension f) k = ckExtension (f ^ k) := by
  induction k with
  | zero => rw [ckProductPow, ckProductOne, pow_zero]
  | succ k ih => rw [ckProductPow, ih, ckProduct_ckExtension, pow_succ]

/-- The CK extension commutes with finite sums (also in `CKSmooth/TaylorSpatial.lean`). -/
private theorem ckExtension_finset_sum' {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → CliffordPolynomial n) :
    ckExtension (∑ i ∈ s, f i) = ∑ i ∈ s, ckExtension (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ckExtension_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ckExtension_add, ih]

/-- **The sum of squares** `z₁^{⊙2} + ⋯ + zₙ^{⊙2}` [BDS82, 15.1, p. 116]. -/
def ckSquareSum (n : ℕ) : CKPolynomial n :=
  ∑ j, ckFueterGeneratorPower j 2

/-- `z₁^{⊙2} + ⋯ + zₙ^{⊙2} = CK(x₁² + ⋯ + xₙ²)`. -/
theorem ckSquareSum_eq_ckExtension (n : ℕ) :
    ckSquareSum n =
      ckExtension (CliffordPolynomial.tmul 1 (∑ j, MvPolynomial.X j ^ 2)) := by
  rw [ckSquareSum, CliffordPolynomial.tmul, TensorProduct.tmul_sum, ckExtension_finset_sum']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ckFueterGeneratorPower_eq_monomial, ckFueterMonomial, MvPolynomial.X_pow_eq_monomial]

/-- **`(z₁^{⊙2} + ⋯ + zₙ^{⊙2})^{k⊙} = CK(|x|^{2k})`** [BDS82, 15.1, p. 116]. -/
theorem ckProductPow_ckSquareSum_eq_ckExtension (n k : ℕ) :
    ckProductPow (ckSquareSum n) k =
      ckExtension (CliffordPolynomial.tmul 1 ((∑ j, MvPolynomial.X j ^ 2) ^ k)) := by
  rw [ckSquareSum_eq_ckExtension, ckProductPow_ckExtension, CliffordPolynomial.tmul,
    Algebra.TensorProduct.tmul_pow, one_pow]

/-- The multi-index `2β`. -/
def ckDoubleExponent {n : ℕ} (β : Fin n → ℕ) : Fin n →₀ ℕ :=
  ∑ i, Finsupp.single i (2 * β i)

@[simp]
theorem ckDoubleExponent_apply {n : ℕ} (β : Fin n → ℕ) (i : Fin n) :
    ckDoubleExponent β i = 2 * β i := by
  simp [ckDoubleExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem degree_ckDoubleExponent {n k : ℕ} {β : Fin n → ℕ}
    (hβ : β ∈ Finset.piAntidiag Finset.univ k) :
    (ckDoubleExponent β).degree = 2 * k := by
  rw [Finsupp.degree_eq_sum]
  simp only [ckDoubleExponent_apply, ← Finset.mul_sum]
  rw [(Finset.mem_piAntidiag.1 hβ).1]

/-- **The CK powers of the sum of squares by the multinomial theorem** [BDS82, 15.1, p. 116]:
`(z₁^{⊙2} + ⋯ + zₙ^{⊙2})^{k⊙} = ∑_{|β| = k} (k!/β!) V_{2β}`, `V_{2β} = CK(x^{2β})`. -/
theorem ckProductPow_ckSquareSum (n k : ℕ) :
    ckProductPow (ckSquareSum n) k =
      ∑ β ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ β : ℝ) • ckFueterMonomial 1 (ckDoubleExponent β) := by
  rw [ckProductPow_ckSquareSum_eq_ckExtension, Finset.sum_pow_eq_sum_piAntidiag,
    CliffordPolynomial.tmul, TensorProduct.tmul_sum, ckExtension_finset_sum']
  refine Finset.sum_congr rfl fun β _ => ?_
  have hm : ∏ i, (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) ℝ) ^ β i =
      MvPolynomial.monomial (ckDoubleExponent β) 1 := by
    rw [ckDoubleExponent, MvPolynomial.monomial_sum_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, MvPolynomial.X_pow_eq_monomial]
  rw [hm, ckFueterMonomial, ← ckExtension_real_smul, CliffordPolynomial.tmul,
    ← TensorProduct.tmul_smul]
  congr 2
  rw [Nat.cast_smul_eq_nsmul ℝ, nsmul_eq_mul]

/-- The multinomial coefficient `k!/β!` for `|β| = k`. -/
theorem multinomial_eq_div {n k : ℕ} {β : Fin n → ℕ} (hβ : β ∈ Finset.piAntidiag Finset.univ k) :
    (Nat.multinomial Finset.univ β : ℝ) = k.factorial / ∏ i, ((β i).factorial : ℝ) := by
  have h := Nat.multinomial_spec Finset.univ β
  rw [(Finset.mem_piAntidiag.1 hβ).1] at h
  have hpos : (0 : ℝ) < ∏ i, ((β i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  rw [eq_div_iff hpos.ne', mul_comm]
  exact_mod_cast h

/-- **The CK product of the Gaussians, term by term** [BDS82, 15.1, p. 116]:
`(cᵏ/k!) (z₁^{⊙2} + ⋯ + zₙ^{⊙2})^{k⊙} = ∑_{|β| = k} ∏ⱼ (c^{βⱼ}/βⱼ!) · z₁^{⊙2β₁} ⊙ ⋯ ⊙ zₙ^{⊙2βₙ}`,
the degree-`2k` part of the CK product of the expansions `∑ₖ (cᵏ/k!) zⱼ^{⊙2k}` of the factors;
the repeated product `ckFueterRepeatedProduct (2β)` is `z₁^{⊙2β₁} ⊙ ⋯ ⊙ zₙ^{⊙2βₙ}` in the
canonical order (`CK/RepeatedProduct.lean`). -/
theorem smul_ckProductPow_ckSquareSum (n k : ℕ) (c : ℝ) :
    (c ^ k / k.factorial) • ckProductPow (ckSquareSum n) k =
      ∑ β ∈ Finset.piAntidiag Finset.univ k,
        (∏ j, c ^ β j / (β j).factorial) • ckFueterRepeatedProduct (ckDoubleExponent β) := by
  rw [ckProductPow_ckSquareSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [smul_smul, ckFueterRepeatedProduct_eq_monomial, multinomial_eq_div hβ,
    Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.1 hβ).1]
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  congr 1
  field_simp

/-! ## Exponential series of CK polynomials -/

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `∑ₖ (cᵏ/k!) Pₖ(x₀, x)`, summed in coordinates. -/
def ckExpSeries (c : ℝ) (P : ℕ → CKPolynomial n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' k, (c ^ k / k.factorial) • 𝔈 (ckRealize n (P k) p))

theorem norm_ckExpSeries_term_le {c M C r : ℝ} {P : ℕ → CKPolynomial n} (hM : 0 ≤ M)
    (hB : ∀ k (p : ℝ × EuclideanPoint n), ‖𝔈 (ckRealize n (P k) p)‖ ≤ (M * ‖p‖ ^ 2) ^ k * C)
    {p : ℝ × EuclideanPoint n} (hp : ‖p‖ ≤ r) (k : ℕ) :
    ‖(c ^ k / k.factorial) • 𝔈 (ckRealize n (P k) p)‖ ≤
      (|c| * M * r ^ 2) ^ k / k.factorial * C := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hB 0 p)
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [norm_smul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
  calc |c| ^ k / k.factorial * ‖𝔈 (ckRealize n (P k) p)‖
      ≤ |c| ^ k / k.factorial * ((M * r ^ 2) ^ k * C) := by
        refine mul_le_mul_of_nonneg_left ((hB k p).trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hC
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) hM
    _ = _ := by rw [mul_assoc, mul_pow]; ring

/-- **The exponential series of CK polynomials converges** under `|Pₖ(p)| ≤ (M ‖p‖²)ᵏ C`. -/
theorem hasSum_ckExpSeries {c M C : ℝ} {P : ℕ → CKPolynomial n} (hM : 0 ≤ M)
    (hB : ∀ k (p : ℝ × EuclideanPoint n), ‖𝔈 (ckRealize n (P k) p)‖ ≤ (M * ‖p‖ ^ 2) ^ k * C)
    (p : ℝ × EuclideanPoint n) :
    HasSum (fun k => (c ^ k / k.factorial) • 𝔈 (ckRealize n (P k) p))
      (𝔈 (ckExpSeries c P p)) := by
  have hs : Summable fun k => (c ^ k / k.factorial) • 𝔈 (ckRealize n (P k) p) :=
    Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|c| * M * ‖p‖ ^ 2)).mul_right C)
      (norm_ckExpSeries_term_le hM hB le_rfl)
  rw [ckExpSeries, LinearEquiv.apply_symm_apply]
  exact hs.hasSum

/-- **The exponential series of monogenic CK polynomials is monogenic on `ℝ^{n+1}`**, `n ≥ 1`,
under `|Pₖ(p)| ≤ (M ‖p‖²)ᵏ C`: Weierstrass' theorem. -/
theorem smoothCKMonogenicOnNhd_ckExpSeries (hn : n ≠ 0) {c M C : ℝ} {P : ℕ → CKPolynomial n}
    (hP : ∀ k, ckDirac (P k) = 0) (hM : 0 ≤ M)
    (hB : ∀ k (p : ℝ × EuclideanPoint n), ‖𝔈 (ckRealize n (P k) p)‖ ≤ (M * ‖p‖ ^ 2) ^ k * C) :
    SmoothCKMonogenicOnNhd (ckExpSeries c P) Set.univ := by
  intro p _
  have hball : SmoothCKMonogenicOnNhd (ckExpSeries c P)
      (Metric.ball (0 : ℝ × EuclideanPoint n) (‖p‖ + 1)) := by
    refine smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn (Nat.one_le_iff_ne_zero.mpr hn)
      Metric.isOpen_ball (l := atTop)
      (F := fun s q => ckRealize n (∑ k ∈ s, (c ^ k / k.factorial) • P k) q)
      (Eventually.of_forall fun s q _ => ?_) ?_
    · refine (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2 ?_ q trivial
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (mem_ckMonogenicSubmodule.2 (hP k))
    · have hT := tendstoUniformlyOn_tsum
        ((Real.summable_pow_div_factorial (|c| * M * (‖p‖ + 1) ^ 2)).mul_right C)
        (f := fun k q => (c ^ k / k.factorial) • 𝔈 (ckRealize n (P k) q))
        (s := Metric.ball (0 : ℝ × EuclideanPoint n) (‖p‖ + 1)) fun k q hq =>
          norm_ckExpSeries_term_le hM hB (mem_ball_zero_iff.1 hq).le k
      refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
      · intro q _
        simp [ckCoordinates, ckExpSeries]
      · intro s q _
        simp [ckCoordinates, map_sum, map_smul]
  exact hball p (mem_ball_zero_iff.2 (lt_add_one _))

/-- **On `x₀ = 0` the exponential series is `e^{c g(x)}`** when `Pₖ(0, x) = g(x)ᵏ`. -/
theorem ckExpSeries_zero_fst (c : ℝ) {P : ℕ → CKPolynomial n} {g : EuclideanPoint n → ℝ}
    (h0 : ∀ k x, ckRealize n (P k) (0, x) = algebraMap ℝ (EuclideanCliffordAlgebra n) (g x ^ k))
    (x : EuclideanPoint n) :
    ckExpSeries c P (0, x) = algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.exp (c * g x)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (c * g x)).smul_const (𝔈 1)
  rw [← Real.exp_eq_exp_ℝ] at h
  have he : (fun k => (c ^ k / k.factorial) • 𝔈 (ckRealize n (P k) (0, x))) =
      fun k => ((c * g x) ^ k / k.factorial) • 𝔈 1 := by
    funext k
    rw [h0, Algebra.algebraMap_eq_smul_one, map_smul, smul_smul, mul_pow]
    ring_nf
  rw [ckExpSeries, he, h.tsum_eq, Algebra.algebraMap_eq_smul_one, ← map_smul,
    LinearEquiv.symm_apply_apply]

/-! ## The Gaussian factors `exp(c zⱼ²)` -/

/-- **The CK extension `exp(c zⱼ²)` of `e^{c xⱼ²}`** [BDS82, 15.1, pp. 115–116]:
`∑ₖ (cᵏ/k!) zⱼ^{⊙2k}`, summed in coordinates. -/
def ckGaussianFactor (c : ℝ) (j : Fin n) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  ckExpSeries c fun k => ckFueterGeneratorPower j (2 * k)

theorem norm_ckRealize_ckFueterGeneratorPower_le (j : Fin n) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (ckRealize n (ckFueterGeneratorPower j (2 * k)) p)‖ ≤
      (ckFueterConst n ^ 2 * ‖p‖ ^ 2) ^ k * ‖𝔈 1‖ := by
  have h := norm_ckRealize_ckFueterMonomial_mul_le (Finsupp.single j (2 * k)) p 1
  rw [mul_one, Finsupp.degree_single, pow_mul, mul_pow] at h
  rwa [ckFueterGeneratorPower_eq_monomial]

/-- **The Taylor expansion `exp(c zⱼ²) = ∑ₖ (cᵏ/k!) zⱼ^{2k}`** [BDS82, 15.1, p. 116], with the
ambient powers of `zⱼ = xⱼ − x₀ eⱼ`, converging in coordinates on `ℝ^{n+1}`. -/
theorem hasSum_ckGaussianFactor (c : ℝ) (j : Fin n) (p : ℝ × EuclideanPoint n) :
    HasSum (fun k => (c ^ k / k.factorial) •
        𝔈 ((p.2 j • 1 - p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n)
          (standardBasisVector j)) ^ (2 * k)))
      (𝔈 (ckGaussianFactor c j p)) := by
  have h := hasSum_ckExpSeries (c := c) (P := fun k => ckFueterGeneratorPower j (2 * k))
    (sq_nonneg _) (norm_ckRealize_ckFueterGeneratorPower_le j) p
  rw [ckGaussianFactor]
  convert h using 4 with k
  rw [← ckRealize_ckFueterVariable, ← Pi.pow_apply, ← map_pow,
    ckFueterVariable_pow_eq_ckFueterMonomial, ckFueterGeneratorPower_eq_monomial]

/-- **`exp(c zⱼ²)` is entire** [BDS82, 15.1, p. 115], `n ≥ 1`: monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_ckGaussianFactor (hn : n ≠ 0) (c : ℝ) (j : Fin n) :
    SmoothCKMonogenicOnNhd (ckGaussianFactor c j) Set.univ :=
  smoothCKMonogenicOnNhd_ckExpSeries hn
    (fun k => by rw [ckFueterGeneratorPower_eq_monomial]; exact ckDirac_ckFueterMonomial 1 _)
    (sq_nonneg _) (norm_ckRealize_ckFueterGeneratorPower_le j)

/-- **`exp(c zⱼ²)` extends `e^{c xⱼ²}`** [BDS82, 15.1, p. 115]. -/
theorem ckGaussianFactor_zero_fst (c : ℝ) (j : Fin n) (x : EuclideanPoint n) :
    ckGaussianFactor c j (0, x) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.exp (c * x j ^ 2)) := by
  rw [ckGaussianFactor]
  refine ckExpSeries_zero_fst c (g := fun x => x j ^ 2) (fun k x => ?_) x
  rw [ckFueterGeneratorPower_eq_monomial, ckRealize_zero_fst, ckFueterMonomial,
    ckBoundaryEval_ckExtension, cliffordPolynomialRealize_tmul, MvPolynomial.eval_monomial]
  simp [pow_mul, Algebra.algebraMap_eq_smul_one]

/-! ## The CK product `∏^⊙ⱼ exp(c zⱼ²)` -/

/-- **The CK product `∏^⊙ⱼ exp(c zⱼ²)`** [BDS82, 15.1, p. 116], as its expansion
`∑ₖ (cᵏ/k!) (z₁² + ⋯ + zₙ²)^{k⊙}`, summed in coordinates; it is the CK extension of
`∏ⱼ e^{c xⱼ²} = e^{c|x|²}` (`ckGaussian_zero_fst_eq_prod`, `eq_ckGaussian_of_zero_fst`). -/
def ckGaussian (c : ℝ) : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  ckExpSeries c (ckProductPow (ckSquareSum n))

theorem norm_ckRealize_ckProductPow_ckSquareSum_le (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (ckRealize n (ckProductPow (ckSquareSum n) k) p)‖ ≤
      (n * ckFueterConst n ^ 2 * ‖p‖ ^ 2) ^ k * ‖𝔈 1‖ := by
  have hsum : ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
      (Nat.multinomial Finset.univ β : ℝ) = (n : ℝ) ^ k := by
    have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℕ)) k
    simp only [one_pow, Finset.prod_const_one, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h
    exact_mod_cast h.symm
  rw [ckProductPow_ckSquareSum, map_sum, Finset.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ β ∈ Finset.piAntidiag Finset.univ k,
        ‖𝔈 (ckRealize n ((Nat.multinomial Finset.univ β : ℝ) •
          ckFueterMonomial 1 (ckDoubleExponent β)) p)‖
      ≤ ∑ β ∈ Finset.piAntidiag Finset.univ k,
          (Nat.multinomial Finset.univ β : ℝ) * ((ckFueterConst n * ‖p‖) ^ (2 * k) * ‖𝔈 1‖) := by
        refine Finset.sum_le_sum fun β hβ => ?_
        rw [map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h := norm_ckRealize_ckFueterMonomial_mul_le (ckDoubleExponent β) p 1
        rwa [mul_one, degree_ckDoubleExponent hβ] at h
    _ = _ := by rw [← Finset.sum_mul, hsum, pow_mul, mul_pow]; ring

/-- **The expansion `∏^⊙ⱼ exp(c zⱼ²) = ∑ₖ (cᵏ/k!) (z₁² + ⋯ + zₙ²)^{k⊙}`** [BDS82, 15.1, p. 116],
converging in coordinates on `ℝ^{n+1}`. -/
theorem hasSum_ckGaussian (c : ℝ) (p : ℝ × EuclideanPoint n) :
    HasSum (fun k => (c ^ k / k.factorial) • 𝔈 (ckRealize n (ckProductPow (ckSquareSum n) k) p))
      (𝔈 (ckGaussian c p)) :=
  hasSum_ckExpSeries (by positivity) norm_ckRealize_ckProductPow_ckSquareSum_le p

/-- **`∏^⊙ⱼ exp(c zⱼ²)` is entire** [BDS82, 15.1, p. 116], `n ≥ 1`: monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_ckGaussian (hn : n ≠ 0) (c : ℝ) :
    SmoothCKMonogenicOnNhd (ckGaussian (n := n) c) Set.univ :=
  smoothCKMonogenicOnNhd_ckExpSeries hn
    (fun k => by rw [ckProductPow_ckSquareSum_eq_ckExtension]; exact ckDirac_ckExtension _)
    (by positivity) norm_ckRealize_ckProductPow_ckSquareSum_le

/-- **`∏^⊙ⱼ exp(c zⱼ²)` extends `e^{c(x₁² + ⋯ + xₙ²)}`** [BDS82, 15.1, p. 116]. -/
theorem ckGaussian_zero_fst (c : ℝ) (x : EuclideanPoint n) :
    ckGaussian c (0, x) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.exp (c * ∑ j, x j ^ 2)) := by
  rw [ckGaussian]
  refine ckExpSeries_zero_fst c (g := fun x => ∑ j, x j ^ 2) (fun k x => ?_) x
  rw [ckProductPow_ckSquareSum_eq_ckExtension, ckRealize_zero_fst, ckBoundaryEval_ckExtension,
    cliffordPolynomialRealize_tmul, Algebra.algebraMap_eq_smul_one]
  simp

/-- **The restriction of `∏^⊙ⱼ exp(c zⱼ²)` is the product of the restrictions**
[BDS82, 15.1, p. 116; 14.11, p. 112]: on `x₀ = 0`, `∏^⊙ⱼ exp(c zⱼ²) = e^{c|x|²}` is the
product `∏ⱼ e^{c xⱼ²}` of the values of the factors, taken in the order `j = 1, …, n`. -/
theorem ckGaussian_zero_fst_eq_prod (c : ℝ) (x : EuclideanPoint n) :
    ckGaussian c (0, x) = (List.ofFn fun j => ckGaussianFactor c j (0, x)).prod := by
  simp only [ckGaussianFactor_zero_fst]
  have hl : (List.ofFn fun j =>
      algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.exp (c * x j ^ 2))) =
      (List.ofFn fun j => Real.exp (c * x j ^ 2)).map (algebraMap ℝ _) :=
    by rw [List.map_ofFn]; rfl
  rw [hl, ← map_list_prod, List.prod_ofFn,
    ckGaussian_zero_fst, Finset.mul_sum, Real.exp_sum]

/-- **`∏^⊙ⱼ exp(c zⱼ²)` is the only monogenic function on `ℝ^{n+1}` extending
`∏ⱼ e^{c xⱼ²}`** [BDS82, 15.1, p. 116; 14.11, p. 112], `n ≥ 1`. -/
theorem eq_ckGaussian_of_zero_fst (hn : n ≠ 0) (c : ℝ)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G Set.univ)
    (h0 : ∀ x : EuclideanPoint n,
      G (0, x) = (List.ofFn fun j => ckGaussianFactor c j (0, x)).prod) :
    G = ckGaussian c := by
  funext p
  refine (eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn) isOpen_univ
    isPreconnected_univ hG (smoothCKMonogenicOnNhd_ckGaussian hn c) isOpen_univ subset_rfl
    (p₀ := (0, 0)) trivial rfl ?_) trivial
  rintro ⟨t, x⟩ - (ht : t = 0)
  subst ht
  rw [h0, ckGaussian_zero_fst_eq_prod]

/-- **`exp(c zⱼ²)` is the only monogenic function on `ℝ^{n+1}` extending `e^{c xⱼ²}`**
[BDS82, 15.1, p. 115], `n ≥ 1`. -/
theorem eq_ckGaussianFactor_of_zero_fst (hn : n ≠ 0) (c : ℝ) (j : Fin n)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G Set.univ)
    (h0 : ∀ x : EuclideanPoint n,
      G (0, x) = algebraMap ℝ (EuclideanCliffordAlgebra n) (Real.exp (c * x j ^ 2))) :
    G = ckGaussianFactor c j := by
  funext p
  refine (eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn) isOpen_univ
    isPreconnected_univ hG (smoothCKMonogenicOnNhd_ckGaussianFactor hn c j) isOpen_univ subset_rfl
    (p₀ := (0, 0)) trivial rfl ?_) trivial
  rintro ⟨t, x⟩ - (ht : t = 0)
  subst ht
  rw [h0, ckGaussianFactor_zero_fst]

end CliffordAnalysis
