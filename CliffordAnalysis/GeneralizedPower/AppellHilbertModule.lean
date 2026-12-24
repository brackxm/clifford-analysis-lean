/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.GeneralizedCKProduct

/-!
# Clifford–Appell modules with reproducing kernel

[DDG23b, §4.1, Theorem 4.2, p. 15]. For a weight `b = (bₖ)`, `bₖ > 0`, the module `HM(Ω_b)` consists of
the Clifford–Appell series `f = ∑ₖ P_k αₖ` with `∑ₖ bₖ |αₖ|² < ∞` (`generalizedCKSeries 0 α`), with
the `Cl_{0,n}`-valued inner product `⟨f, g⟩ = ∑ₖ bₖ ᾱₖ γₖ` (`appellInner`, Definition 4.1) and the
norm `‖f‖ = (Re ⟨f, f⟩)^{1/2} = (∑ₖ bₖ |αₖ|²)^{1/2}` (`appellNorm`), `Ω_b` the set where
`∑ₖ |x|^{2k}/bₖ < ∞`.

* `cliffordAbs_generalizedCKSeries_le_appellNorm` — **the evaluation is bounded**,
  `|f(x)| ≤ (∑ₖ |x|^{2k}/bₖ)^{1/2} ‖f‖` on `Ω_b`, from (3.10) and Cauchy–Schwarz; the source's
  bound (4.3) has the larger factor `2ⁿ` under the root.
* `summable_appellKernel`, `summable_appellKernelCoeff`, `appellInner_appellKernelCoeff` — **the
  reproducing kernel** (4.4) `K_b(x, y) = ∑ₖ P_k(x) P̄_k(y)/bₖ` converges on `Ω_b × Ω_b`, `K_y` has
  coefficients `P̄_k(y)/bₖ` in `HM(Ω_b)`, and `⟨K_y, f⟩ = f(y)`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Filter Topology

open scoped Nat

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The inner product of `HM(Ω_b)`** [DDG23b, Definition 4.1, p. 14], on coefficients:
`⟨∑ₖ P_k αₖ, ∑ₖ P_k γₖ⟩ = ∑ₖ bₖ ᾱₖ γₖ`. -/
def appellInner (b : ℕ → ℝ) (α γ : ℕ → EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' k, 𝔈 (b k • (cliffordConj (α k) * γ k)))

/-- **The norm of `HM(Ω_b)`** [DDG23b, Definition 4.1, p. 14]: `‖f‖ = (Re ⟨f, f⟩)^{1/2}`. -/
def appellNorm (b : ℕ → ℝ) (α : ℕ → EuclideanCliffordAlgebra n) : ℝ :=
  √(cliffordScalarCoord n (appellInner b α α))

theorem appellNorm_nonneg (b : ℕ → ℝ) (α : ℕ → EuclideanCliffordAlgebra n) : 0 ≤ appellNorm b α :=
  Real.sqrt_nonneg _

private theorem cliffordScalarCoord_cliffordConj_mul_self_eq (a : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj a * a) = cliffordAbs a ^ 2 :=
  (cliffordAbs_sq_eq_cliffordScalarCoord a).symm

/-- `|a b| ≤ 2ⁿ |a| |b|` (the source's `2^{n/2}` [BDS82, 1.11], weakened). -/
theorem cliffordAbs_mul_le (a b : EuclideanCliffordAlgebra n) :
    cliffordAbs (a * b) ≤ 2 ^ n * (cliffordAbs a * cliffordAbs b) := by
  have h := cliffordInnerZero_mul_self_le a b
  rw [cliffordInnerZero_self, cliffordInnerZero_self, cliffordInnerZero_self] at h
  have hsq : ∀ c : EuclideanCliffordAlgebra n,
      ∑ s, ((euclideanCliffordBasis n).repr c s) ^ 2 = cliffordAbs c ^ 2 := fun c => by
    rw [cliffordAbs_sq]; rfl
  rw [hsq, hsq, hsq] at h
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h3 : cliffordAbs (a * b) ^ 2 ≤ (2 ^ n * (cliffordAbs a * cliffordAbs b)) ^ 2 := by
    have := cliffordAbs_nonneg a
    have := cliffordAbs_nonneg b
    have h4 : 0 < (2 : ℝ) ^ n := by positivity
    nlinarith [sq_nonneg (cliffordAbs a * cliffordAbs b), mul_nonneg (mul_nonneg ‹0 ≤ cliffordAbs a›
      ‹0 ≤ cliffordAbs b›) (mul_nonneg ‹0 ≤ cliffordAbs a› ‹0 ≤ cliffordAbs b›)]
  exact (pow_le_pow_iff_left₀ (cliffordAbs_nonneg _) (mul_nonneg (by positivity)
    (mul_nonneg (cliffordAbs_nonneg a) (cliffordAbs_nonneg b))) two_ne_zero).1 h3

private theorem cliffordAbs_cliffordConj (a : EuclideanCliffordAlgebra n) :
    cliffordAbs (cliffordConj a) = cliffordAbs a := by
  have h : cliffordAbs (cliffordConj a) ^ 2 = cliffordAbs a ^ 2 := by
    rw [cliffordAbs_sq_eq_cliffordScalarCoord, cliffordAbs_sq_eq_cliffordScalarCoord,
      cliffordConj_cliffordConj, cliffordScalarCoord_mul_comm]
  exact (pow_left_inj₀ (cliffordAbs_nonneg _) (cliffordAbs_nonneg _) two_ne_zero).1 h

/-- The terms `bₖ ᾱₖ γₖ` are summable when `∑ bₖ |αₖ|²` and `∑ bₖ |γₖ|²` converge. -/
theorem summable_appellInner_terms {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    {α γ : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2)
    (hγ : Summable fun k => b k * cliffordAbs (γ k) ^ 2) :
    Summable fun k => 𝔈 (b k • (cliffordConj (α k) * γ k)) := by
  refine Summable.of_norm_bounded ((hα.add hγ).mul_left (2 ^ n)) fun k => ?_
  refine (norm_coord_le_cliffordAbs _).trans ?_
  rw [cliffordAbs_smul, abs_of_nonneg (hb k)]
  have h1 := cliffordAbs_mul_le (cliffordConj (α k)) (γ k)
  rw [cliffordAbs_cliffordConj] at h1
  have h2 := two_mul_le_add_sq (cliffordAbs (α k)) (cliffordAbs (γ k))
  have h3 : (0 : ℝ) ≤ 2 ^ n := by positivity
  calc b k * cliffordAbs (cliffordConj (α k) * γ k)
      ≤ b k * (2 ^ n * (cliffordAbs (α k) * cliffordAbs (γ k))) :=
        mul_le_mul_of_nonneg_left h1 (hb k)
    _ ≤ 2 ^ n * (b k * cliffordAbs (α k) ^ 2 + b k * cliffordAbs (γ k) ^ 2) := by
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hb k) h3)
        nlinarith [mul_nonneg (hb k) h3, mul_nonneg (cliffordAbs_nonneg (α k))
          (cliffordAbs_nonneg (γ k))]

/-- `‖f‖² = ∑ₖ bₖ |αₖ|²` when the series converges. -/
theorem appellNorm_sq {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2) :
    appellNorm b α ^ 2 = ∑' k, b k * cliffordAbs (α k) ^ 2 := by
  set L : EuclideanCliffordCoordinates n →L[ℝ] ℝ :=
    (cliffordScalarCoord n ∘ₗ (𝔈).symm.toLinearMap).toContinuousLinearMap
  have hterm : ∀ k, L (𝔈 (b k • (cliffordConj (α k) * α k))) = b k * cliffordAbs (α k) ^ 2 :=
    fun k => by
      simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_smul,
        cliffordScalarCoord_cliffordConj_mul_self_eq, smul_eq_mul]
  have hre : cliffordScalarCoord n (appellInner b α α) = ∑' k, b k * cliffordAbs (α k) ^ 2 := by
    rw [show cliffordScalarCoord n (appellInner b α α) = L (∑' k, 𝔈 (b k • (cliffordConj (α k) *
      α k))) from rfl, L.map_tsum (summable_appellInner_terms hb hα hα)]
    exact tsum_congr hterm
  rw [appellNorm, Real.sq_sqrt (hre ▸ tsum_nonneg fun k => mul_nonneg (hb k) (sq_nonneg _)), hre]

/-! ## Theorem 4.2: the evaluation is bounded -/

/-- **Cauchy–Schwarz for series**: `∑ fₖ gₖ ≤ (∑ fₖ²)^{1/2} (∑ gₖ²)^{1/2}`. -/
theorem tsum_mul_le_sqrt_mul_sqrt {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hf2 : Summable fun k => f k ^ 2) (hg2 : Summable fun k => g k ^ 2) :
    ∑' k, f k * g k ≤ √(∑' k, f k ^ 2) * √(∑' k, g k ^ 2) := by
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two hf hg
    (by simpa [Real.rpow_two] using hf2) (by simpa [Real.rpow_two] using hg2)
  simpa [Real.rpow_two, Real.sqrt_eq_rpow] using h

/-- `rᵏ |αₖ| ≤ (r^{2k}/bₖ + bₖ |αₖ|²)/2`, so `∑ₖ rᵏ |αₖ|` converges on `Ω_b`. -/
theorem summable_pow_mul_cliffordAbs {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (hrb : Summable fun k => r ^ (2 * k) / b k) :
    Summable fun k => r ^ k * cliffordAbs (α k) :=
  ((hrb.add hα).mul_left (1 / 2)).of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg hr k) (cliffordAbs_nonneg _)) fun k => by
      have hbk := hb k
      have h := two_mul_le_add_sq (r ^ k / √(b k)) (√(b k) * cliffordAbs (α k))
      rw [div_pow, mul_pow, Real.sq_sqrt hbk.le, ← pow_mul, mul_comm k 2] at h
      have hs : √(b k) ≠ 0 := (Real.sqrt_pos.2 hbk).ne'
      calc r ^ k * cliffordAbs (α k) = r ^ k / √(b k) * (√(b k) * cliffordAbs (α k)) := by
            field_simp
        _ ≤ 1 / 2 * (r ^ (2 * k) / b k + b k * cliffordAbs (α k) ^ 2) := by linarith

/-- **The evaluation on `HM(Ω_b)` is bounded** [DDG23b, Theorem 4.2, (4.3), p. 15]:
`|f(x)| ≤ (∑ₖ |x|^{2k}/bₖ)^{1/2} ‖f‖` at `x ∈ Ω_b`, `n ≥ 1`, by (3.10) and Cauchy–Schwarz. -/
theorem cliffordAbs_generalizedCKSeries_le_appellNorm (hn : n ≠ 0) {b : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2) {p : ℝ × EuclideanPoint n}
    (hp : Summable fun k => ckNorm p ^ (2 * k) / b k) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      √(∑' k, ckNorm p ^ (2 * k) / b k) * appellNorm b α := by
  have hs := summable_pow_mul_cliffordAbs hb hα (ckNorm_nonneg p) hp
  have hs' : Summable fun k => ‖𝔈 (α k)‖ * ckNorm p ^ k :=
    hs.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (ckNorm_nonneg p) k))
      fun k => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_coord_le_cliffordAbs _)
          (pow_nonneg (ckNorm_nonneg p) k)
  refine (cliffordAbs_generalizedCKSeries_zero_le hn hs').trans ?_
  have hf : ∀ k, 0 ≤ ckNorm p ^ k / √(b k) := fun k =>
    div_nonneg (pow_nonneg (ckNorm_nonneg p) k) (Real.sqrt_nonneg _)
  have hg : ∀ k, 0 ≤ √(b k) * cliffordAbs (α k) := fun k =>
    mul_nonneg (Real.sqrt_nonneg _) (cliffordAbs_nonneg _)
  have hf2 : ∀ k, (ckNorm p ^ k / √(b k)) ^ 2 = ckNorm p ^ (2 * k) / b k := fun k => by
    rw [div_pow, Real.sq_sqrt (hb k).le, ← pow_mul, mul_comm k 2]
  have hg2 : ∀ k, (√(b k) * cliffordAbs (α k)) ^ 2 = b k * cliffordAbs (α k) ^ 2 := fun k => by
    rw [mul_pow, Real.sq_sqrt (hb k).le]
  have hCS := tsum_mul_le_sqrt_mul_sqrt hf hg (by simpa only [hf2] using hp)
    (by simpa only [hg2] using hα)
  simp only [hf2, hg2] at hCS
  rw [← Real.sqrt_sq (appellNorm_nonneg b α), appellNorm_sq (fun k => (hb k).le) hα]
  refine le_of_eq_of_le (tsum_congr fun k => ?_) hCS
  have hs0 : √(b k) ≠ 0 := (Real.sqrt_pos.2 (hb k)).ne'
  field_simp

/-- [DDG23b, Theorem 4.2, (4.3), p. 15], with the source's factor:
`|f(x)| ≤ (2ⁿ ∑ₖ |x|^{2k}/bₖ)^{1/2} ‖f‖`. -/
theorem cliffordAbs_generalizedCKSeries_le_two_pow_appellNorm (hn : n ≠ 0) {b : ℕ → ℝ}
    (hb : ∀ k, 0 < b k) {α : ℕ → EuclideanCliffordAlgebra n}
    (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2) {p : ℝ × EuclideanPoint n}
    (hp : Summable fun k => ckNorm p ^ (2 * k) / b k) :
    cliffordAbs (generalizedCKSeries 0 α p) ≤
      √(2 ^ n * ∑' k, ckNorm p ^ (2 * k) / b k) * appellNorm b α := by
  refine (cliffordAbs_generalizedCKSeries_le_appellNorm hn hb hα hp).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (appellNorm_nonneg b α))
  have h0 : 0 ≤ ∑' k, ckNorm p ^ (2 * k) / b k :=
    tsum_nonneg fun k => div_nonneg (pow_nonneg (ckNorm_nonneg p) _) (hb k).le
  have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith

/-! ## Theorem 4.2: the reproducing kernel -/

/-- The coefficients `P̄_k(y)/bₖ` of `K_y = K_b(·, y)`. -/
def appellKernelCoeff (b : ℕ → ℝ) (y : ℝ × EuclideanPoint n) (k : ℕ) : EuclideanCliffordAlgebra n :=
  (b k)⁻¹ • cliffordConj (ckRealize n (ckAppellPolynomial n k) y)

/-- **`K_y ∈ HM(Ω_b)`** [DDG23b, Theorem 4.2, p. 15]: `∑ₖ bₖ |P̄_k(y)/bₖ|² < ∞` for `y ∈ Ω_b`. -/
theorem summable_appellKernelCoeff (hn : n ≠ 0) {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {y : ℝ × EuclideanPoint n} (hy : Summable fun k => ckNorm y ^ (2 * k) / b k) :
    Summable fun k => b k * cliffordAbs (appellKernelCoeff b y k) ^ 2 :=
  hy.of_nonneg_of_le (fun k => mul_nonneg (hb k).le (sq_nonneg _)) fun k => by
    have hP := cliffordAbs_ckAppellPolynomial_le hn k y
    have h2 : cliffordAbs (ckRealize n (ckAppellPolynomial n k) y) ^ 2 ≤ ckNorm y ^ (2 * k) := by
      rw [mul_comm 2 k, pow_mul]
      exact pow_le_pow_left₀ (cliffordAbs_nonneg _) hP 2
    rw [appellKernelCoeff, cliffordAbs_smul, cliffordAbs_cliffordConj, abs_inv,
      abs_of_pos (hb k)]
    calc b k * ((b k)⁻¹ * cliffordAbs (ckRealize n (ckAppellPolynomial n k) y)) ^ 2
        = cliffordAbs (ckRealize n (ckAppellPolynomial n k) y) ^ 2 / b k := by
          field_simp
      _ ≤ ckNorm y ^ (2 * k) / b k := div_le_div_of_nonneg_right h2 (hb k).le

/-- The coefficient bound `‖𝔈 αₖ‖ |x|ᵏ ≤ |x|ᵏ |αₖ|` turns `∑ₖ |x|ᵏ |αₖ| < ∞` into the summability
`generalizedCKSeries` asks for. -/
theorem summable_norm_coord_mul_pow {α : ℕ → EuclideanCliffordAlgebra n} {r : ℝ} (hr : 0 ≤ r)
    (hs : Summable fun k => r ^ k * cliffordAbs (α k)) :
    Summable fun k => ‖𝔈 (α k)‖ * r ^ k :=
  hs.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr k)) fun k => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_coord_le_cliffordAbs _) (pow_nonneg hr k)

/-- **The reproducing kernel converges** [DDG23b, Theorem 4.2, (4.4), p. 15]:
`K_b(x, y) = ∑ₖ P_k(x) P̄_k(y)/bₖ` converges absolutely for `x, y ∈ Ω_b`, `n ≥ 1`. -/
theorem summable_appellKernel (hn : n ≠ 0) {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {x y : ℝ × EuclideanPoint n} (hx : Summable fun k => ckNorm x ^ (2 * k) / b k)
    (hy : Summable fun k => ckNorm y ^ (2 * k) / b k) :
    Summable fun k => 𝔈 (ckRealize n (ckAppellPolynomial n k) x * appellKernelCoeff b y k) := by
  refine Summable.of_norm_bounded ((hx.add hy).mul_left (1 / 2)) fun k => ?_
  refine (norm_coord_le_cliffordAbs _).trans ((cliffordAbs_ckAppellPolynomial_mul_le hn k x _).trans ?_)
  rw [appellKernelCoeff, cliffordAbs_smul, cliffordAbs_cliffordConj, abs_inv, abs_of_pos (hb k)]
  have hP := cliffordAbs_ckAppellPolynomial_le hn k y
  have hx0 := pow_nonneg (ckNorm_nonneg x) k
  have hy0 := pow_nonneg (ckNorm_nonneg y) k
  have hbk := hb k
  have h2 := two_mul_le_add_sq (ckNorm x ^ k) (ckNorm y ^ k)
  rw [← pow_mul, ← pow_mul, mul_comm k 2] at h2
  calc ckNorm x ^ k * ((b k)⁻¹ * cliffordAbs (ckRealize n (ckAppellPolynomial n k) y))
      ≤ ckNorm x ^ k * ((b k)⁻¹ * ckNorm y ^ k) := by gcongr
    _ = (ckNorm x ^ k * ckNorm y ^ k) / b k := by field_simp
    _ ≤ 1 / 2 * (ckNorm x ^ (2 * k) / b k + ckNorm y ^ (2 * k) / b k) := by
        rw [← add_div, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hbk.le

/-- **The reproducing property** [DDG23b, Theorem 4.2, p. 15]: `⟨K_y, f⟩ = f(y)` for
`f = ∑ₖ P_k αₖ ∈ HM(Ω_b)` and `y ∈ Ω_b`, `n ≥ 1`. -/
theorem appellInner_appellKernelCoeff (hn : n ≠ 0) {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    {α : ℕ → EuclideanCliffordAlgebra n} (hα : Summable fun k => b k * cliffordAbs (α k) ^ 2)
    {y : ℝ × EuclideanPoint n} (hy : Summable fun k => ckNorm y ^ (2 * k) / b k) :
    appellInner b (appellKernelCoeff b y) α = generalizedCKSeries 0 α y := by
  have hs := summable_norm_coord_mul_pow (ckNorm_nonneg y)
    (summable_pow_mul_cliffordAbs hb hα (ckNorm_nonneg y) hy)
  apply (𝔈).injective
  rw [appellInner, LinearEquiv.apply_symm_apply, ← (hasSum_generalizedCKSeries_zero hn hs).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [appellKernelCoeff, LinearMap.map_smul, cliffordConj_cliffordConj, smul_mul_assoc,
    smul_smul, mul_inv_cancel₀ (hb k).ne', one_smul]

/-! ## Theorem 4.3: the range of the Fueter–Sce map on `HS(Ω_c)` -/

/-- The weight `bₖ = c_{k+n−1} (k!)²/((n + k − 1)!)²` of (4.5), `n = 2m + 1`. -/
def fueterSceWeight (m : ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  c (k + 2 * m) * (k ! : ℝ) ^ 2 / ((2 * m + k) ! : ℝ) ^ 2

/-- The coefficients `βₖ = γₙ (n + k − 1)!/k! α_{k+n−1}` of (4.6), `n = 2m + 1`. -/
def fueterSceCoeff (m : ℕ) (β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)) (k : ℕ) :
    EuclideanCliffordAlgebra (2 * m + 1) :=
  (fueterSceConst m * ((2 * m + k) ! / k ! : ℝ)) • β (2 * m + k)

/-- `bₖ |βₖ|² = γₙ² c_{k+n−1} |α_{k+n−1}|²`, termwise. -/
theorem fueterSceWeight_mul_cliffordAbs_fueterSceCoeff_sq (m : ℕ) (c : ℕ → ℝ)
    (β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)) (k : ℕ) :
    fueterSceWeight m c k * cliffordAbs (fueterSceCoeff m β k) ^ 2 =
      fueterSceConst m ^ 2 * (c (k + 2 * m) * cliffordAbs (β (k + 2 * m)) ^ 2) := by
  rw [fueterSceWeight, fueterSceCoeff, cliffordAbs_smul, mul_pow, sq_abs, add_comm (2 * m) k]
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : ((k + 2 * m) ! : ℝ) ≠ 0 := by positivity
  rw [add_comm k (2 * m)]
  field_simp

/-- **The norm identity of Theorem 4.3** [DDG23b, Theorem 4.3, p. 16], on coefficients:
`∑ₖ bₖ |βₖ|² = γₙ² ∑_{k ≥ n−1} cₖ |αₖ|²`; in particular `β ∈ ℓ²(b)` when `α ∈ ℓ²(c)`. -/
theorem hasSum_fueterSceWeight_mul (m : ℕ) {c : ℕ → ℝ}
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)} (hβ : Summable fun k => c k * cliffordAbs (β k) ^ 2) :
    HasSum (fun k => fueterSceWeight m c k * cliffordAbs (fueterSceCoeff m β k) ^ 2)
      (fueterSceConst m ^ 2 * (∑' k, c k * cliffordAbs (β k) ^ 2 -
        ∑ k ∈ range (2 * m), c k * cliffordAbs (β k) ^ 2)) := by
  simp only [fueterSceWeight_mul_cliffordAbs_fueterSceCoeff_sq]
  refine HasSum.mul_left _ ?_
  rw [← hβ.sum_add_tsum_nat_add (2 * m), add_sub_cancel_left]
  exact ((summable_nat_add_iff (2 * m)).2 hβ).hasSum

/-- The derivatives on the axis of a slice power series: `f⁽ᵏ⁾(0)/k! = cₖ`. -/
theorem iteratedDeriv_sliceSeries_axis {R : ℝ} (hR : 0 < R) {β : ℕ → EuclideanCliffordAlgebra n}
    (hβ : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (β k)‖ * r ^ k) (k : ℕ) :
    (k ! : ℝ)⁻¹ • (𝔈).symm (iteratedDeriv k
      (fun t => 𝔈 (sliceSeries 0 β (ckParavector ((t, 0) : ℝ × EuclideanPoint n)))) 0) = β k :=
  iteratedDeriv_powSeries_zero hR hβ (fun t _ => sliceSeries_ckParavector_axis β t) k

/-- **Theorem 4.3, the norm** [DDG23b, Theorem 4.3, p. 16]: for `f = ∑ₖ xᵏ αₖ ∈ HS(Ω_c)` with a
positive radius of convergence,
`‖Δ^{(n−1)/2} f‖²_{HM(Ω_b)} = γₙ² (‖f‖²_{HS(Ω_c)} − ∑_{k ≤ n−2} cₖ |f⁽ᵏ⁾(0)|²/(k!)²)`. -/
theorem appellNorm_fueterSceCoeff_sq (m : ℕ) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)} (hβ : Summable fun k => c k * cliffordAbs (β k) ^ 2)
    {R : ℝ} (hR : 0 < R) (hβR : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (β k)‖ * r ^ k) :
    appellNorm (fueterSceWeight m c) (fueterSceCoeff m β) ^ 2 =
      fueterSceConst m ^ 2 * (appellNorm c β ^ 2 - ∑ k ∈ range (2 * m),
        c k * cliffordAbs ((euclideanCliffordCoordinateEquiv (2 * m + 1)).symm (iteratedDeriv k (fun t => euclideanCliffordCoordinateEquiv (2 * m + 1)
          (sliceSeries 0 β (ckParavector ((t, 0) : ℝ × EuclideanPoint (2 * m + 1)))) ) 0)) ^ 2 /
            (k ! : ℝ) ^ 2) := by
  have h := hasSum_fueterSceWeight_mul m hβ
  have hb : ∀ k, 0 ≤ fueterSceWeight m c k := fun k => by unfold fueterSceWeight; have := hc (k + 2 * m); positivity
  rw [appellNorm_sq hb h.summable, h.tsum_eq, appellNorm_sq hc hβ]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  have hd := iteratedDeriv_sliceSeries_axis hR hβR k
  rw [← hd, cliffordAbs_smul, abs_inv, Nat.abs_cast, mul_pow, inv_pow]
  field_simp

/-- **Theorem 4.3, the series** [DDG23b, Theorem 4.3 and its proof, p. 16]: on `|x| < R`, where
`∑ₖ |αₖ| rᵏ` converges for `r < R`, `Δ^{(n−1)/2} ∑ₖ xᵏ αₖ = ∑ₖ P_k(x) βₖ` with `βₖ` of (4.6). -/
theorem smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff (m : ℕ) {R : ℝ}
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβR : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖euclideanCliffordCoordinateEquiv (2 * m + 1) (β k)‖ * r ^ k)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : ckNorm p < R) :
    smoothCKLaplacian^[m] (fun q => sliceSeries 0 β (ckParavector q)) p =
      generalizedCKSeries 0 (fueterSceCoeff m β) p := by
  rw [smoothCKLaplacian_iterate_sliceSeries m hβR hp, ← generalizedCKSeries_smul]
  congr 1
  funext k
  rw [fueterSceCoeff, smul_smul]

/-- On `Ω_c` a weighted `ℓ²` sequence gives a convergent power series: if `∑ₖ cₖ |αₖ|² < ∞` and
`∑ₖ r^{2k}/cₖ < ∞`, then `∑ₖ |αₖ| sᵏ < ∞` for `s ≤ r`. -/
theorem summable_norm_coord_mul_pow_of_weight {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    {β : ℕ → EuclideanCliffordAlgebra n} (hβ : Summable fun k => c k * cliffordAbs (β k) ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (hrc : Summable fun k => r ^ (2 * k) / c k) :
    ∀ s, 0 ≤ s → s ≤ r → Summable fun k => ‖𝔈 (β k)‖ * s ^ k := fun _ hs hsr =>
  (summable_norm_coord_mul_pow hr (summable_pow_mul_cliffordAbs hc hβ hr hrc)).of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hs k)) fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsr k) (norm_nonneg _)

/-- A point of the interior of `Ω_c` lies on a smaller sphere than a point of `Ω_c`. -/
theorem exists_lt_of_mem_interior {c : ℕ → ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p ∈ interior {q : ℝ × EuclideanPoint n | Summable fun k => ckNorm q ^ (2 * k) / c k}) :
    ∃ r, ckNorm p < r ∧ Summable fun k => r ^ (2 * k) / c k := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  rcases eq_or_ne p 0 with rfl | hp0
  · refine ⟨ckNorm ((ε / 2, 0) : ℝ × EuclideanPoint n), ?_, hball ?_⟩
    · simp [ckNorm, ckNormSq, euclideanNormSq, Real.sqrt_pos, half_pos hε]
    · simp only [Metric.mem_ball]
      simp [abs_of_pos hε]
      exact hε
  · have hn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    have hc : 0 < ckNorm p := Real.sqrt_pos.2 (ckNormSq_pos hp0)
    set t : ℝ := ε / (2 * ‖p‖)
    have ht : 0 < t := by positivity
    refine ⟨ckNorm ((1 + t) • p), ?_, hball ?_⟩
    · rw [ckNorm_smul, abs_of_pos (by linarith)]
      nlinarith
    · rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      simp only [t]
      field_simp
      linarith

/-- **Theorem 4.3** [DDG23b, Theorem 4.3, p. 16], with the source's hypotheses `c₀ = 1` and `c`
non-decreasing: for `f = ∑ₖ xᵏ αₖ ∈ HS(Ω_c)`, `Δ^{(n−1)/2} f = ∑ₖ P_k βₖ` on the interior of `Ω_c`,
with `βₖ` of (4.6), and `β` has finite norm in `HM(Ω_b)` (`hasSum_fueterSceWeight_mul`). -/
theorem smoothCKLaplacian_iterate_sliceSeries_of_mem_interior (m : ℕ) {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hcm : Monotone c) {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k => c k * cliffordAbs (β k) ^ 2) {p : ℝ × EuclideanPoint (2 * m + 1)}
    (hp : p ∈ interior {q : ℝ × EuclideanPoint (2 * m + 1) |
      Summable fun k => ckNorm q ^ (2 * k) / c k}) :
    smoothCKLaplacian^[m] (fun q => sliceSeries 0 β (ckParavector q)) p =
      generalizedCKSeries 0 (fueterSceCoeff m β) p := by
  have hc : ∀ k, 0 < c k := fun k => lt_of_lt_of_le (by rw [hc0]; norm_num) (hcm (Nat.zero_le k))
  obtain ⟨r, hpr, hr⟩ := exists_lt_of_mem_interior hp
  exact smoothCKLaplacian_iterate_sliceSeries_eq_fueterSceCoeff m (fun s hs hsr =>
    summable_norm_coord_mul_pow_of_weight hc hβ ((ckNorm_nonneg p).trans hpr.le) hr s hs hsr.le) hpr

/-! ## Proposition 4.4 and Corollary 4.5 -/

/-- The preimage coefficients `αₖ = (k − n + 1)!/(γₙ k!) β_{k−n+1}`, `0` for `k ≤ n − 2`
[DDG23b, proof of Proposition 4.4, p. 17]. -/
def fueterSceInvCoeff (m : ℕ) (α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)) (k : ℕ) :
    EuclideanCliffordAlgebra (2 * m + 1) :=
  if 2 * m ≤ k then ((k - 2 * m) ! / k ! / fueterSceConst m : ℝ) • α (k - 2 * m) else 0

theorem fueterSceCoeff_fueterSceInvCoeff (m : ℕ) (α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)) :
    fueterSceCoeff m (fueterSceInvCoeff m α) = α := by
  funext k
  rw [fueterSceCoeff, fueterSceInvCoeff, ite_eq_left (by omega), Nat.add_sub_cancel_left, smul_smul]
  have h1 : (k ! : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * m + k) ! : ℝ) ≠ 0 := by positivity
  have h3 := fueterSceConst_ne_zero m
  rw [show fueterSceConst m * ((2 * m + k) ! / k ! : ℝ) * (k ! / (2 * m + k) ! / fueterSceConst m) = 1
    by field_simp, one_smul]

/-- `cₖ |αₖ|²` for the preimage coefficients: `b_{k−n+1} |β_{k−n+1}|²/γₙ²`. -/
theorem summable_fueterSceInvCoeff (m : ℕ) {c : ℕ → ℝ} {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => fueterSceWeight m c k * cliffordAbs (α k) ^ 2) :
    Summable fun k => c k * cliffordAbs (fueterSceInvCoeff m α k) ^ 2 := by
  refine (summable_nat_add_iff (2 * m)).1 ((hα.mul_left (fueterSceConst m ^ 2)⁻¹).congr fun k => ?_)
  have h := fueterSceWeight_mul_cliffordAbs_fueterSceCoeff_sq m c (fueterSceInvCoeff m α) k
  rw [fueterSceCoeff_fueterSceInvCoeff] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (fueterSceConst_ne_zero m)), one_mul]

/-- **The Fueter–Sce map is onto** [DDG23b, Proposition 4.4, p. 17], with the hypotheses of
Theorem 4.3: every `g = ∑ₖ P_k βₖ ∈ HM(Ω_b)` is `Δ^{(n−1)/2} f` on the interior of `Ω_c` for some
`f = ∑ₖ xᵏ αₖ ∈ HS(Ω_c)`. -/
theorem exists_smoothCKLaplacian_iterate_sliceSeries_eq (m : ℕ) {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hcm : Monotone c) {α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hα : Summable fun k => fueterSceWeight m c k * cliffordAbs (α k) ^ 2) :
    ∃ β : ℕ → EuclideanCliffordAlgebra (2 * m + 1),
      Summable (fun k => c k * cliffordAbs (β k) ^ 2) ∧
      ∀ p ∈ interior {q : ℝ × EuclideanPoint (2 * m + 1) |
          Summable fun k => ckNorm q ^ (2 * k) / c k},
        smoothCKLaplacian^[m] (fun q => sliceSeries 0 β (ckParavector q)) p =
          generalizedCKSeries 0 α p :=
  ⟨fueterSceInvCoeff m α, summable_fueterSceInvCoeff m hα, fun p hp => by
    rw [smoothCKLaplacian_iterate_sliceSeries_of_mem_interior m hc0 hcm
      (summable_fueterSceInvCoeff m hα) hp, fueterSceCoeff_fueterSceInvCoeff]⟩

/-- **The Fueter–Sce map is an isometry up to `|γₙ|` on `HS⁰_c`** [DDG23b, Corollary 4.5, p. 18]:
for `f = ∑ₖ xᵏ αₖ` with `f(0) = ⋯ = f^{(n−2)}(0) = 0`, `‖Δ^{(n−1)/2} f‖ = |γₙ| ‖f‖`. -/
theorem appellNorm_fueterSceCoeff (m : ℕ) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)} (hβ : Summable fun k => c k * cliffordAbs (β k) ^ 2)
    (hβ0 : ∀ k < 2 * m, β k = 0) :
    appellNorm (fueterSceWeight m c) (fueterSceCoeff m β) = |fueterSceConst m| * appellNorm c β := by
  have h := hasSum_fueterSceWeight_mul m hβ
  have hb : ∀ k, 0 ≤ fueterSceWeight m c k := fun k => by
    unfold fueterSceWeight; have := hc (k + 2 * m); positivity
  have h0 : ∑ k ∈ range (2 * m), c k * cliffordAbs (β k) ^ 2 = 0 :=
    sum_eq_zero fun k hk => by rw [hβ0 k (mem_range.1 hk), cliffordAbs_zero]; ring
  have hsq : appellNorm (fueterSceWeight m c) (fueterSceCoeff m β) ^ 2 =
      (|fueterSceConst m| * appellNorm c β) ^ 2 := by
    rw [appellNorm_sq hb h.summable, h.tsum_eq, h0, sub_zero, mul_pow, sq_abs, appellNorm_sq hc hβ]
  exact (pow_left_inj₀ (appellNorm_nonneg _ _) (mul_nonneg (abs_nonneg _) (appellNorm_nonneg _ _))
    two_ne_zero).1 hsq

/-- **The inner product is preserved up to `γₙ²` on `HS⁰_c`** [DDG23b, Corollary 4.5, p. 18]:
`⟨Δ^{(n−1)/2} f, Δ^{(n−1)/2} g⟩ = γₙ² ⟨f, g⟩`. -/
theorem appellInner_fueterSceCoeff (m : ℕ) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {β δ : ℕ → EuclideanCliffordAlgebra (2 * m + 1)}
    (hβ : Summable fun k => c k * cliffordAbs (β k) ^ 2)
    (hδ : Summable fun k => c k * cliffordAbs (δ k) ^ 2) (hβ0 : ∀ k < 2 * m, β k = 0) :
    appellInner (fueterSceWeight m c) (fueterSceCoeff m β) (fueterSceCoeff m δ) =
      fueterSceConst m ^ 2 • appellInner c β δ := by
  have hs := summable_appellInner_terms hc hβ hδ
  have hterm : ∀ k, euclideanCliffordCoordinateEquiv (2 * m + 1) (fueterSceWeight m c k • (cliffordConj (fueterSceCoeff m β k) *
      fueterSceCoeff m δ k)) = fueterSceConst m ^ 2 •
        euclideanCliffordCoordinateEquiv (2 * m + 1) (c (k + 2 * m) • (cliffordConj (β (k + 2 * m)) * δ (k + 2 * m))) := fun k => by
    rw [← map_smul, smul_smul]
    congr 1
    rw [fueterSceCoeff, fueterSceCoeff, LinearMap.map_smul, smul_mul_smul_comm, smul_smul,
      fueterSceWeight, add_comm (2 * m) k]
    congr 1
    have h1 : (k ! : ℝ) ≠ 0 := by positivity
    have h2 : ((k + 2 * m) ! : ℝ) ≠ 0 := by positivity
    field_simp
  have h0 : ∑ k ∈ range (2 * m), euclideanCliffordCoordinateEquiv (2 * m + 1) (c k • (cliffordConj (β k) * δ k)) = 0 :=
    sum_eq_zero fun k hk => by rw [hβ0 k (mem_range.1 hk), map_zero, zero_mul, smul_zero, map_zero]
  rw [appellInner, appellInner, tsum_congr hterm, tsum_const_smul'', map_smul,
    ← hs.sum_add_tsum_nat_add (2 * m), h0, zero_add]

/-- [DDG23b, Corollary 4.5, p. 18], **as printed**: `‖Δ^{(n−1)/2} f‖ = γₙ ‖f‖` fails for `n = 3`,
where `γ₃ = −2 < 0`, already for `f = x²`. -/
theorem appellNorm_fueterSceCoeff_printed :
    ¬ ∀ (m : ℕ) (c : ℕ → ℝ) (β : ℕ → EuclideanCliffordAlgebra (2 * m + 1)), (∀ k, 0 ≤ c k) →
      Summable (fun k => c k * cliffordAbs (β k) ^ 2) → (∀ k < 2 * m, β k = 0) →
      appellNorm (fueterSceWeight m c) (fueterSceCoeff m β) = fueterSceConst m * appellNorm c β := by
  intro h
  set β : ℕ → EuclideanCliffordAlgebra 3 := fun k => if k = 2 then 1 else 0
  have hs : Summable fun k => (1 : ℝ) * cliffordAbs (β k) ^ 2 :=
    summable_of_ne_finset_zero (s := {2}) fun k hk => by
      rw [Finset.mem_singleton] at hk; simp [β, hk]
  have hβ0 : ∀ k < 2 * 1, β k = 0 := fun k hk => by simp [β, show k ≠ 2 by omega]
  have h1 := h 1 (fun _ => 1) β (fun _ => zero_le_one) hs hβ0
  rw [appellNorm_fueterSceCoeff 1 (fun _ => zero_le_one) hs hβ0] at h1
  have hpos : 0 < appellNorm (fun _ => 1) β := by
    have hn := appellNorm_sq (fun _ => zero_le_one) hs
    rw [tsum_eq_single 2 fun k hk => by simp [β, hk]] at hn
    simp only [β, ite_true, cliffordAbs_one, one_pow, mul_one] at hn
    nlinarith [appellNorm_nonneg (fun _ => (1 : ℝ)) β]
  have hγ : fueterSceConst 1 = -2 := by rw [fueterSceConst_eq]; norm_num
  rw [hγ, abs_neg, abs_two] at h1
  linarith

end CliffordAnalysis
