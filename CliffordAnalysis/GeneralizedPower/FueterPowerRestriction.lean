/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterGaussian
public import CliffordAnalysis.Transform.CliffordHermiteGaussianSquare
public import ClassicalAnalysis.Calculus.InverseCoordinateClosedForm

/-!
# The Fueter transform on `x₀ = 0`, and `Ft[zⁿ, Pₖ]`, `Ft[izⁿ, Pₖ]`, `Ft[z⁻ⁿ, Pₖ]`, `Ft[iz⁻ⁿ, Pₖ]`

[DBPS14, Lemma 1, pp. 5–6]. The operators `D_r(n) = (r⁻¹∂ᵣ)ⁿ` and `D^r(n) = (∂ᵣ r⁻¹)ⁿ` of the closed
form of `Ft` (`fueterTransform_eqOn`) only differentiate in `r`, so on `x₀ = 0` the Fueter
transform only sees `f` on the imaginary axis:

`Ft[f, Pₖ](0, x) = (2k + m − 1)!! (D_r(K)[Re f(ir)] + ω D^r(K)[Im f(ir)]) Pₖ(x)`,
`K = k + (m − 1)/2` (`fueterTransform_zero_fst`). For `f(ir) = w rᵖ`, `p ∈ ℤ`, this is
`(2k + m − 1)!! r^{p−2K} (Re w ∏_{j<K}(p − 2j) + ω Im w ∏_{j<K}(p − 2j − 1)) Pₖ(x)`
(`fueterTransform_zero_fst_of_slice`). With the integer powers `xʲ = rʲ (Re iʲ + ω Im iʲ)` of the
vector variable (`cliffordVectorZPow`, `cliffordVectorZPow_eq`), Lemma 1 follows: `Ft[h, Pₖ]` is
monogenic on `x ≠ 0` (Fueter's theorem) with the restriction `c xᵉ Pₖ` (or `c xᵉ/r Pₖ`), i.e. it is
the CK extension `c CK[xᵉ Pₖ]` there (`IsNormalCKExtension`):

* `fueterTransform_pow_eq_zero` — `Ft[zⁿ, Pₖ] = 0` for `n < 2k + m − 1`;
* `isNormalCKExtension_fueterTransform_pow` — `Ft[zⁿ, Pₖ] = c_{1,n} CK[x^{n−(2k+m−1)} Pₖ]`;
* `isNormalCKExtension_fueterTransform_I_mul_pow` —
  `Ft[izⁿ, Pₖ] = (−1)^K (2k + m − 1)!! c_{2,n} CK[x^{n−(2k+m−2)}/r Pₖ]`;
* `isNormalCKExtension_fueterTransform_inv_pow` —
  `Ft[z⁻ⁿ, Pₖ] = (2k + m − 1)!! c_{3,n} CK[x^{−(n+2k+m−1)} Pₖ]`, `n ≥ 1`;
* `isNormalCKExtension_fueterTransform_I_mul_inv_pow` —
  `Ft[iz⁻ⁿ, Pₖ] = (2k + m − 1)!! c_{4,n} CK[x^{−(n+2k+m−2)}/r Pₖ]`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex Finset
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m k : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Integer powers of the vector variable -/

/-- `x⁻¹ = −x/|x|²`, the inverse of `x ≠ 0` in `ℝ_{0,m}`. -/
def cliffordVectorInv (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (-(euclideanNormSq x)⁻¹) • ιₘ x

/-- The integer powers `xʲ` of the vector variable: `xʲ` for `j ≥ 0`, `(x⁻¹)^{−j}` for `j < 0`. -/
def cliffordVectorZPow (x : EuclideanPoint m) (j : ℤ) : EuclideanCliffordAlgebra m :=
  if 0 ≤ j then ιₘ x ^ j.toNat else cliffordVectorInv x ^ (-j).toNat

private theorem euclideanNormSq_ne_zero {x : EuclideanPoint m} (hx : x ≠ 0) :
    euclideanNormSq x ≠ 0 := fun h => hx (euclideanNormSq_eq_zero_iff.1 h)

theorem ι_mul_cliffordVectorInv {x : EuclideanPoint m} (hx : x ≠ 0) :
    ιₘ x * cliffordVectorInv x = 1 := by
  rw [cliffordVectorInv, mul_smul_comm, ι_mul_ι_self x, smul_smul]
  rw [show -(euclideanNormSq x)⁻¹ * -euclideanNormSq x = 1 by
    field_simp [euclideanNormSq_ne_zero hx]]
  exact one_smul _ _

private theorem omega_mul_omega {x : EuclideanPoint m} (hx : x ≠ 0) :
    ((√(euclideanNormSq x))⁻¹ • ιₘ x) * ((√(euclideanNormSq x))⁻¹ • ιₘ x) =
      -(1 : EuclideanCliffordAlgebra m) := by
  rw [smul_mul_smul_comm, ι_mul_ι_self x, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (euclideanNormSq_nonneg x),
    show ((euclideanNormSq x)⁻¹ * -euclideanNormSq x) = -1 by
      field_simp [euclideanNormSq_ne_zero hx], neg_one_smul]

/-- `(a + ωb)ω = −b + ωa` in coordinates. -/
private theorem axial_mul_omega {x : EuclideanPoint m} (hx : x ≠ 0) (a b : ℝ) :
    (a • (1 : EuclideanCliffordAlgebra m) + b • ((√(euclideanNormSq x))⁻¹ • ιₘ x)) *
        ((√(euclideanNormSq x))⁻¹ • ιₘ x) =
      (-b) • (1 : EuclideanCliffordAlgebra m) + a • ((√(euclideanNormSq x))⁻¹ • ιₘ x) := by
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, omega_mul_omega hx]
  module

/-- **`xʲ = rʲ (Re iʲ + ω Im iʲ)`** for `x ≠ 0`, `j ∈ ℤ`, `r = |x|`, `ω = x/r`. -/
theorem cliffordVectorZPow_eq {x : EuclideanPoint m} (hx : x ≠ 0) (j : ℤ) :
    cliffordVectorZPow x j = (√(euclideanNormSq x) ^ j) •
      (((I : ℂ) ^ j).re • (1 : EuclideanCliffordAlgebra m) +
        ((I : ℂ) ^ j).im • ((√(euclideanNormSq x))⁻¹ • ιₘ x)) := by
  have hr : (√(euclideanNormSq x)) ≠ 0 := (sqrt_euclideanNormSq_pos hx).ne'
  set o : EuclideanCliffordAlgebra m := (√(euclideanNormSq x))⁻¹ • ιₘ x
  have hι : ιₘ x = √(euclideanNormSq x) • o := by
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hinv : cliffordVectorInv x = (√(euclideanNormSq x))⁻¹ • (-o) := by
    have hrr := Real.sq_sqrt (euclideanNormSq_nonneg x)
    rw [cliffordVectorInv, hι, smul_smul, smul_neg, ← neg_smul]
    congr 1
    generalize √(euclideanNormSq x) = r at hrr hr ⊢
    rw [← hrr]
    field_simp
  -- powers of `o` and of `−o` against the powers of `i` and of `−i`
  have hpos : ∀ n : ℕ, o ^ n = ((I : ℂ) ^ n).re • (1 : EuclideanCliffordAlgebra m) +
      ((I : ℂ) ^ n).im • o := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, axial_mul_omega hx, pow_succ]
      simp only [mul_I_re, mul_I_im]
      rfl
  have hneg : ∀ n : ℕ, (-o) ^ n = ((-I : ℂ) ^ n).re • (1 : EuclideanCliffordAlgebra m) +
      ((-I : ℂ) ^ n).im • o := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, mul_neg, axial_mul_omega hx, pow_succ]
      simp only [mul_neg, mul_I_re, mul_I_im, neg_re, neg_im, neg_neg]
      module
  unfold cliffordVectorZPow
  split_ifs with hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [Int.toNat_natCast, hι, smul_pow, hpos, zpow_natCast, zpow_natCast]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hn
    rw [neg_neg, Int.toNat_natCast, hinv, smul_pow, hneg, zpow_neg, zpow_natCast, zpow_neg,
      zpow_natCast, inv_pow, show (I ^ n)⁻¹ = (-I) ^ n by rw [← inv_pow, Complex.inv_I]]

/-! ## The restriction to `x₀ = 0` -/

private theorem invDeriv_iterate_const_mul (c : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    invDeriv^[n] (fun σ => c * g σ) = fun σ => c * invDeriv^[n] g σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext σ
    simp only [invDeriv, deriv_const_mul_field']
    ring

private theorem derivInv_iterate_const_mul (c : ℝ) (g : ℝ → ℝ) (n : ℕ) :
    derivInv^[n] (fun σ => c * g σ) = fun σ => c * derivInv^[n] g σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext σ
    simp only [derivInv, mul_div_assoc, deriv_const_mul_field']

/-- **The Fueter transform on `x₀ = 0`** [DBPS14, p. 6]: for `(0, x) ∈ Ω̃`, `r = |x|`,
`Ft[f, Pₖ](0, x) = (2k + m − 1)!! (D_r(K)[Re f(ir)] + ω D^r(K)[Im f(ir)]) Pₖ(x)`, with the
one-variable `D_r(K) = (r⁻¹ d/dr)^K` (`invDeriv`) and `D^r(K) = (d/dr r⁻¹)^K` (`derivInv`). -/
theorem fueterTransform_zero_fst (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {x : EuclideanPoint m}
    (hx : ((0 : ℝ), x) ∈ radialAxialDomain m (planeToC ⁻¹' Ξ)) :
    fueterTransform m k f P (0, x) =
      ((((2 * k + m - 1)‼ : ℝ) * invDeriv^[k + (m - 1) / 2] (fun σ => (f (σ * I)).re)
          (√(euclideanNormSq x))) • (1 : EuclideanCliffordAlgebra m) +
        (((2 * k + m - 1)‼ : ℝ) * derivInv^[k + (m - 1) / 2] (fun σ => (f (σ * I)).im)
          (√(euclideanNormSq x))) • ((√(euclideanNormSq x))⁻¹ • ιₘ x)) *
        cliffordPolynomialRealize m P x := by
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hj : ∀ t ∈ planeToC ⁻¹' Ξ, t 1 ≠ 0 := fun t ht => (pos_of_mem_planeToC_preimage hΞpos t ht).ne'
  rw [fueterTransform_eqOn hm hΞ hΞpos hf hP hx]
  simp only [radialAxialMul, radialPlanePoint]
  rw [invCoordDeriv_iterate_apply_vec hΞ' hj (contDiffOn_holPlaneRe hΞ hf) _ hx,
    derivInvCoord_iterate_apply_vec hΞ' hj (contDiffOn_holPlaneIm hΞ hf) _ hx]
  have e1 : (fun σ => holPlaneRe f ![0, σ]) = fun σ : ℝ => (f (σ * I)).re := by
    funext σ; simp [holPlaneRe, planeToC]
  have e2 : (fun σ => holPlaneIm f ![0, σ]) = fun σ : ℝ => (f (σ * I)).im := by
    funext σ; simp [holPlaneIm, planeToC]
  rw [e1, e2]

/-- **The restriction for `f(ir) = w rᵖ`**: `Ft[f, Pₖ](0, x) = (2k + m − 1)!!
(Re w ∏_{j<K}(p − 2j) + ω Im w ∏_{j<K}(p − 2j − 1)) r^{p−2K} Pₖ(x)`. -/
theorem fueterTransform_zero_fst_of_slice (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {x : EuclideanPoint m}
    (hx0 : x ≠ 0) (hx : ((0 : ℝ), x) ∈ radialAxialDomain m (planeToC ⁻¹' Ξ)) {w : ℂ} {p : ℤ}
    (hslice : ∀ σ : ℝ, 0 < σ → f (σ * I) = w * (σ : ℂ) ^ p) :
    fueterTransform m k f P (0, x) =
      ((((2 * k + m - 1)‼ : ℝ) * w.re * (∏ j ∈ range (k + (m - 1) / 2), ((p : ℝ) - 2 * j)) *
            √(euclideanNormSq x) ^ (p - 2 * (k + (m - 1) / 2 : ℕ))) • (1 : EuclideanCliffordAlgebra m) +
          (((2 * k + m - 1)‼ : ℝ) * w.im * (∏ j ∈ range (k + (m - 1) / 2), ((p : ℝ) - 2 * j - 1)) *
            √(euclideanNormSq x) ^ (p - 2 * (k + (m - 1) / 2 : ℕ))) •
            ((√(euclideanNormSq x))⁻¹ • ιₘ x)) * cliffordPolynomialRealize m P x := by
  have hr := sqrt_euclideanNormSq_pos hx0
  have hU : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hre : EqOn (fun σ : ℝ => (f (σ * I)).re) (fun σ : ℝ => w.re * σ ^ p) (Set.Ioi 0) :=
    fun σ hσ => by simp only [hslice σ hσ, ← ofReal_zpow, re_mul_ofReal]
  have him : EqOn (fun σ : ℝ => (f (σ * I)).im) (fun σ : ℝ => w.im * σ ^ p) (Set.Ioi 0) :=
    fun σ hσ => by simp only [hslice σ hσ, ← ofReal_zpow, im_mul_ofReal]
  rw [fueterTransform_zero_fst hm hΞ hΞpos hf hP hx,
    invDeriv_iterate_congr hU hre _ hr, derivInv_iterate_congr hU him _ hr,
    invDeriv_iterate_const_mul, derivInv_iterate_const_mul]
  dsimp only
  rw [invDeriv_iterate_zpow p _ hr.ne', derivInv_iterate_zpow p _ hr.ne']
  push_cast
  ring_nf

/-- **Linearity** [DBPS14, p. 5]: `Ft[c₁h₁ + c₂h₂, Pₖ] = c₁ Ft[h₁, Pₖ] + c₂ Ft[h₂, Pₖ]` on `Ω`,
`c₁, c₂ ∈ ℝ`. -/
theorem fueterTransform_linear (hm : Odd m) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {h₁ h₂ : ℂ → ℂ} (hh₁ : DifferentiableOn ℂ h₁ Ξ)
    (hh₂ : DifferentiableOn ℂ h₂ Ξ) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (c₁ c₂ : ℝ) :
    EqOn (fueterTransform m k (fun z => c₁ * h₁ z + c₂ * h₂ z) P)
      (c₁ • fueterTransform m k h₁ P + c₂ • fueterTransform m k h₂ P)
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := fun p hp => by
  rw [fueterTransform_add hm hΞ hΞpos (hh₁.const_mul _) (hh₂.const_mul _) hP hp, Pi.add_apply,
    fueterTransform_const_smul hm hΞ hΞpos hh₁ hP c₁ hp,
    fueterTransform_const_smul hm hΞ hΞpos hh₂ hP c₂ hp]
  rfl

/-! ## Products and powers of `i` -/

private theorem I_pow_re_of_odd {j : ℕ} (hj : Odd j) : ((I : ℂ) ^ j).re = 0 := by
  obtain ⟨i, rfl⟩ := hj
  rw [pow_succ, pow_mul, I_sq, mul_I_re]
  simp [neg_one_pow_eq_ite]
  split_ifs <;> simp

private theorem I_pow_im_of_even {j : ℕ} (hj : Even j) : ((I : ℂ) ^ j).im = 0 := by
  obtain ⟨i, rfl⟩ := hj
  rw [← two_mul, pow_mul, I_sq]
  simp [neg_one_pow_eq_ite]
  split_ifs <;> simp

private theorem I_zpow_re_of_odd {j : ℤ} (hj : Odd j) : ((I : ℂ) ^ j).re = 0 := by
  obtain ⟨i, rfl⟩ := hj
  rw [zpow_add₀ I_ne_zero, zpow_mul, zpow_two, I_mul_I, zpow_one, mul_I_re]
  rcases Int.even_or_odd i with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [show l + l = 2 * l by ring, zpow_mul]; simp
  · rw [zpow_add₀ (by norm_num), zpow_mul]; simp

private theorem I_zpow_im_of_even {j : ℤ} (hj : Even j) : ((I : ℂ) ^ j).im = 0 := by
  obtain ⟨i, rfl⟩ := hj
  rw [← two_mul, zpow_mul, zpow_two, I_mul_I]
  rcases Int.even_or_odd i with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [show l + l = 2 * l by ring, zpow_mul]; simp
  · rw [zpow_add₀ (by norm_num), zpow_mul]; simp

/-- `iᵖ = (−1)^K i^{p−2K}`. -/
private theorem I_zpow_eq (p : ℤ) (K : ℕ) :
    (I : ℂ) ^ p = (-1) ^ K * (I : ℂ) ^ (p - 2 * (K : ℤ)) := by
  rw [zpow_sub₀ I_ne_zero, zpow_mul, zpow_two, I_mul_I, zpow_natCast]
  field_simp

/-- `∏_{j<K} (2i − 2j) = 2^K i!/(i − K)!` for `K ≤ i`. -/
private theorem prod_two_mul_sub {i K : ℕ} (hK : K ≤ i) :
    ∏ j ∈ range K, ((2 * i : ℕ) - 2 * (j : ℝ)) = 2 ^ K * i ! / ((i - K)! : ℝ) := by
  have h1 : ∏ j ∈ range K, ((2 * i : ℕ) - 2 * (j : ℝ)) = 2 ^ K * ((i.descFactorial K : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← Finset.card_range K, ← Finset.prod_const,
      Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have h2 := Nat.factorial_mul_descFactorial hK
  rw [h1, eq_div_iff (by positivity), ← h2]
  push_cast; ring

/-- `(a + 2K)!! = ∏_{j<K} (a + 2 + 2j) a!!`. -/
private theorem doubleFactorial_add_two_mul (a K : ℕ) :
    (((a + 2 * K)‼ : ℕ) : ℝ) = (∏ j ∈ range K, ((a : ℝ) + 2 + 2 * j)) * ((a‼ : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show a + 2 * (K + 1) = a + 2 * K + 2 by ring, Nat.doubleFactorial_add_two,
      Finset.prod_range_succ, Nat.cast_mul, ih]
    push_cast; ring

/-! ## Lemma 1 -/

private theorem fueter_restriction_compare (Q o : EuclideanCliffordAlgebra m)
    (a₁ b₁ c s₂ a₂ b₂ : ℝ) (h1 : a₁ = c * (s₂ * a₂)) (h2 : b₁ = c * (s₂ * b₂)) :
    (a₁ • (1 : EuclideanCliffordAlgebra m) + b₁ • o) * Q =
      c • ((s₂ • (a₂ • (1 : EuclideanCliffordAlgebra m) + b₂ • o)) * Q) := by
  rw [show s₂ • (a₂ • (1 : EuclideanCliffordAlgebra m) + b₂ • o) = (s₂ * a₂) • 1 + (s₂ * b₂) • o by
      module, h1, h2, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc]
  module

private theorem upper_subset :
    (univ ×ˢ {x : EuclideanPoint m | x ≠ 0}) ⊆ radialAxialDomain m (planeToC ⁻¹' {z : ℂ | 0 < z.im}) :=
  fun _ hp => (mem_radialAxialDomain_upper (m := m)).2 hp.2

private theorem isX0NormalNhd_ne_zero :
    IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} (univ ×ˢ {x : EuclideanPoint m | x ≠ 0}) :=
  isX0NormalNhd_univ_prod isOpen_ne

/-- The shape of all four parts of Lemma 1: for `f` holomorphic in the upper half plane with
`f(ir) = w rᵖ`, `Ft[f, Pₖ]` is the CK extension on `x ≠ 0` of `c rᵉ (Re iᵉ + ω Im iᵉ) Pₖ`, whenever
`(2k + m − 1)!! r^{p−2K} Re w ∏_{j<K}(p − 2j) = c rᵉ Re iᵉ` and likewise for the imaginary parts. -/
private theorem isNormalCKExtension_of_slice (hm : Odd m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {w : ℂ} {p : ℤ}
    (hslice : ∀ σ : ℝ, 0 < σ → f (σ * I) = w * (σ : ℂ) ^ p)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {c : ℝ} {e₁ e₂ : ℤ}
    (hg : ∀ x : EuclideanPoint m, x ≠ 0 → g x = c • ((√(euclideanNormSq x) ^ e₁) •
      (((I : ℂ) ^ e₂).re • (1 : EuclideanCliffordAlgebra m) +
        ((I : ℂ) ^ e₂).im • ((√(euclideanNormSq x))⁻¹ • ιₘ x)) * cliffordPolynomialRealize m P x))
    (hre : ∀ r : ℝ, 0 < r → ((2 * k + m - 1)‼ : ℝ) * r ^ (p - 2 * (k + (m - 1) / 2 : ℕ)) *
      (w.re * ∏ j ∈ range (k + (m - 1) / 2), ((p : ℝ) - 2 * j)) = c * (r ^ e₁ * ((I : ℂ) ^ e₂).re))
    (him : ∀ r : ℝ, 0 < r → ((2 * k + m - 1)‼ : ℝ) * r ^ (p - 2 * (k + (m - 1) / 2 : ℕ)) *
      (w.im * ∏ j ∈ range (k + (m - 1) / 2), ((p : ℝ) - 2 * j - 1)) = c * (r ^ e₁ * ((I : ℂ) ^ e₂).im)) :
    IsNormalCKExtension (fueterTransform m k f P) g {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) := by
  refine ⟨isX0NormalNhd_ne_zero, (smoothCKMonogenicOnNhd_fueterTransform hm isOpen_upperHalfPlaneSet
    (fun z hz => hz) hf hP).mono upper_subset, fun x hx => ?_⟩
  have hr := sqrt_euclideanNormSq_pos hx
  rw [fueterTransform_zero_fst_of_slice hm isOpen_upperHalfPlaneSet (fun z hz => hz) hf hP hx
    (upper_subset ⟨trivial, hx⟩) hslice, hg x hx]
  exact fueter_restriction_compare _ _ _ _ _ _ _ _ (by linear_combination hre _ hr)
    (by linear_combination him _ hr)

private theorem neg_one_pow_re' (K : ℕ) : ((-1 : ℂ) ^ K).re = (-1) ^ K := by
  rw [show ((-1 : ℂ) ^ K) = (((-1 : ℝ) ^ K : ℝ) : ℂ) by push_cast; rfl, ofReal_re]

private theorem neg_one_pow_im' (K : ℕ) : ((-1 : ℂ) ^ K).im = 0 := by
  rw [show ((-1 : ℂ) ^ K) = (((-1 : ℝ) ^ K : ℝ) : ℂ) by push_cast; rfl, ofReal_im]

/-- Lemma 1 in the shape `f(ir) = i^q rᵖ`: the constant `c` is read off the parity of `q`. -/
private theorem isNormalCKExtension_of_slice_I (hm : Odd m) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {q p : ℤ}
    (hslice : ∀ σ : ℝ, 0 < σ → f (σ * I) = I ^ q * (σ : ℂ) ^ p)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {c : ℝ}
    (hg : ∀ x : EuclideanPoint m, x ≠ 0 → g x = c •
      ((√(euclideanNormSq x) ^ (p - 2 * (k + (m - 1) / 2 : ℕ))) •
        (((I : ℂ) ^ (q - 2 * (k + (m - 1) / 2 : ℕ))).re • (1 : EuclideanCliffordAlgebra m) +
          ((I : ℂ) ^ (q - 2 * (k + (m - 1) / 2 : ℕ))).im • ((√(euclideanNormSq x))⁻¹ • ιₘ x)) *
        cliffordPolynomialRealize m P x))
    (hre : ((I : ℂ) ^ (q - 2 * (k + (m - 1) / 2 : ℕ))).re ≠ 0 →
      ((2 * k + m - 1)‼ : ℝ) * (-1) ^ (k + (m - 1) / 2) *
        ∏ j ∈ range (k + (m - 1) / 2), ((p : ℝ) - 2 * j) = c)
    (him : ((I : ℂ) ^ (q - 2 * (k + (m - 1) / 2 : ℕ))).im ≠ 0 →
      ((2 * k + m - 1)‼ : ℝ) * (-1) ^ (k + (m - 1) / 2) *
        ∏ j ∈ range (k + (m - 1) / 2), ((p : ℝ) - 2 * j - 1) = c) :
    IsNormalCKExtension (fueterTransform m k f P) g {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) := by
  set K := k + (m - 1) / 2
  refine isNormalCKExtension_of_slice hm hf hP hslice hg (fun r _ => ?_) (fun r _ => ?_)
  · rw [I_zpow_eq q K]
    simp only [mul_re, neg_one_pow_re', neg_one_pow_im', zero_mul, sub_zero]
    by_cases h : ((I : ℂ) ^ (q - 2 * (K : ℤ))).re = 0
    · rw [h]; ring
    · rw [← hre h]; ring
  · rw [I_zpow_eq q K]
    simp only [mul_im, neg_one_pow_re', neg_one_pow_im', zero_mul, add_zero]
    by_cases h : ((I : ℂ) ^ (q - 2 * (K : ℤ))).im = 0
    · rw [h]; ring
    · rw [← him h]; ring

private theorem even_of_I_zpow_re_ne_zero {j : ℤ} (h : ((I : ℂ) ^ j).re ≠ 0) : Even j := by
  by_contra h'
  exact h (I_zpow_re_of_odd (Int.not_even_iff_odd.1 h'))

private theorem odd_of_I_zpow_im_ne_zero {j : ℤ} (h : ((I : ℂ) ^ j).im ≠ 0) : Odd j := by
  by_contra h'
  exact h (I_zpow_im_of_even (Int.not_odd_iff_even.1 h'))

/-- `∏_{j<K}(n + 2j) (n − 2)!! = (n + 2K − 2)!!` for `n ≥ 1`. -/
private theorem prod_add_two_mul_doubleFactorial {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    (∏ j ∈ range K, ((n : ℝ) + 2 * j)) * (((n - 2)‼ : ℕ) : ℝ) = (((n + 2 * K - 2)‼ : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih]
    have h : (n + 2 * (K + 1) - 2)‼ = (n + 2 * K) * (n + 2 * K - 2)‼ := by
      rcases Nat.lt_or_ge (n + 2 * K) 2 with h | h
      · have : n + 2 * K = 1 := by omega
        rw [show n + 2 * (K + 1) - 2 = n + 2 * K by omega, this]; rfl
      · rw [show n + 2 * (K + 1) - 2 = (n + 2 * K - 2) + 2 by omega, Nat.doubleFactorial_add_two,
          show n + 2 * K - 2 + 2 = n + 2 * K by omega]
    rw [h]
    push_cast
    ring

/-- `∏_{j=1}^K (n − (2j − 1)) = ∏_{j<K} (n − 2j − 1)`. -/
private theorem prod_Icc_sub_odd (x : ℝ) (K : ℕ) :
    ∏ j ∈ Icc 1 K, (x - (2 * j - 1)) = ∏ j ∈ range K, (x - 2 * j - 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast; ring

private theorem prod_neg_sub (y : ℝ) (K : ℕ) :
    ∏ j ∈ range K, (-y - 2 * (j : ℝ)) = (-1) ^ K * ∏ j ∈ range K, (y + 2 * j) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ]; ring

/-- **[DBPS14, Lemma 1], `Ft[zⁿ, Pₖ]` for `n < 2k + m − 1`**: `Ft[zⁿ, Pₖ] = 0`. -/
theorem fueterTransform_pow_eq_zero (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : n < 2 * k + m - 1) :
    fueterTransform m k (· ^ n) P = 0 := by
  rw [fueterTransform_pow_eq_ckRealize, ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_zero
    ((mem_homogeneousMonogenicSubmodule _).1 hP).1 ((mem_homogeneousMonogenicSubmodule _).1 hP).2
    (by obtain ⟨M, rfl⟩ := hm; omega), map_zero]

private theorem two_mul_K (hm : Odd m) : 2 * k + m - 1 = 2 * (k + (m - 1) / 2) := by
  obtain ⟨M, rfl⟩ := hm; omega

/-- **[DBPS14, Lemma 1], `Ft[zⁿ, Pₖ]` for `n ≥ 2k + m − 1`**: on `x ≠ 0`, `Ft[zⁿ, Pₖ]` is the CK
extension of `c_{1,n} x^{n−(2k+m−1)} Pₖ(x)`, i.e. `Ft[zⁿ, Pₖ] = c_{1,n} CK[x^{n−(2k+m−1)} Pₖ]`, with
`c_{1,n} = (−2)^{k+(m−1)/2} (2k + m − 1)!! ⌊n/2⌋!/(⌊n/2⌋ − (k + (m − 1)/2))!`. -/
theorem isNormalCKExtension_fueterTransform_pow (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : 2 * k + m - 1 ≤ n) :
    IsNormalCKExtension (fueterTransform m k (· ^ n) P)
      (fun x => ((-2) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) * ((n / 2)! : ℝ) /
          ((n / 2 - (k + (m - 1) / 2))! : ℝ)) •
        (ιₘ x ^ (n - (2 * k + m - 1)) * cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) := by
  set K := k + (m - 1) / 2 with hK
  have h2K := two_mul_K (k := k) hm
  refine isNormalCKExtension_of_slice hm (p := n) (w := I ^ n) (e₁ := (n : ℤ) - 2 * K)
    (e₂ := (n : ℤ) - 2 * K)
    (c := (-2) ^ K * ((2 * k + m - 1)‼ : ℝ) * ((n / 2)! : ℝ) / ((n / 2 - K)! : ℝ))
    (by fun_prop : Differentiable ℂ fun z : ℂ => z ^ n).differentiableOn hP
    (fun σ _ => by rw [zpow_natCast, mul_pow, mul_comm]) (fun x hx => ?_) (fun r hr => ?_)
    (fun r hr => ?_)
  · rw [← cliffordVectorZPow_eq hx, cliffordVectorZPow, ite_eq_left (by omega),
      show ((n : ℤ) - 2 * K).toNat = n - (2 * k + m - 1) by omega]
  · rw [← zpow_natCast I n, I_zpow_eq n K]
    simp only [mul_re]
    rw [show ((-1 : ℂ) ^ K).re = (-1) ^ K by
      rw [show ((-1 : ℂ) ^ K) = (((-1 : ℝ) ^ K : ℝ) : ℂ) by push_cast; rfl, ofReal_re],
      show ((-1 : ℂ) ^ K).im = 0 by
      rw [show ((-1 : ℂ) ^ K) = (((-1 : ℝ) ^ K : ℝ) : ℂ) by push_cast; rfl, ofReal_im]]
    rcases Nat.even_or_odd n with ⟨i, rfl⟩ | hodd
    · rw [show i + i = 2 * i by ring] at *
      have hiK : K ≤ i := by omega
      rw [show ((2 * i : ℕ) : ℤ) - 2 * K = 2 * (i - K : ℕ) by push_cast [hiK]; ring]
      have := prod_two_mul_sub hiK
      push_cast at this ⊢
      rw [show (2 * i) / 2 = i by omega, this, neg_pow (2 : ℝ) K]
      field_simp
      ring
    · rw [I_zpow_re_of_odd (by obtain ⟨i, rfl⟩ := hodd; exact ⟨i - K, by push_cast; omega⟩)]
      simp
  · rw [← zpow_natCast I n, I_zpow_eq n K]
    simp only [mul_im]
    rw [show ((-1 : ℂ) ^ K).re = (-1) ^ K by
      rw [show ((-1 : ℂ) ^ K) = (((-1 : ℝ) ^ K : ℝ) : ℂ) by push_cast; rfl, ofReal_re],
      show ((-1 : ℂ) ^ K).im = 0 by
      rw [show ((-1 : ℂ) ^ K) = (((-1 : ℝ) ^ K : ℝ) : ℂ) by push_cast; rfl, ofReal_im]]
    rcases Nat.even_or_odd n with heven | ⟨i, rfl⟩
    · rw [I_zpow_im_of_even (by obtain ⟨i, rfl⟩ := heven; exact ⟨i - K, by push_cast; omega⟩)]
      simp
    · have hiK : K ≤ i := by omega
      rw [show ((2 * i + 1 : ℕ) : ℤ) - 2 * K = 2 * (i - K : ℕ) + 1 by push_cast [hiK]; ring]
      have := prod_two_mul_sub hiK
      have e : ∏ j ∈ range K, (((2 * i + 1 : ℕ) : ℤ) - 2 * (j : ℝ) - 1) =
          ∏ j ∈ range K, ((2 * i : ℕ) - 2 * (j : ℝ)) := by
        refine Finset.prod_congr rfl fun j _ => ?_; push_cast; ring
      push_cast at e this ⊢
      rw [e, show (2 * i + 1) / 2 = i by omega, this, neg_pow (2 : ℝ) K]
      field_simp
      ring

/-- **[DBPS14, Lemma 1], `Ft[izⁿ, Pₖ]`**: on `x ≠ 0`,
`Ft[izⁿ, Pₖ] = (−1)^{k+(m−1)/2} (2k + m − 1)!! c_{2,n} CK[x^{n−(2k+m−2)}/r Pₖ]`, with
`c_{2,n} = ∏_{j=1}^{k+(m−1)/2} (n − (2j − 1))` for even `n` and `∏_{j=0}^{k+(m−3)/2} (n − 2j)` for odd
`n`. -/
theorem isNormalCKExtension_fueterTransform_I_mul_pow (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) :
    IsNormalCKExtension (fueterTransform m k (fun z => I * z ^ n) P)
      (fun x => ((-1) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
          (if Even n then ∏ j ∈ Icc 1 (k + (m - 1) / 2), ((n : ℝ) - (2 * j - 1))
            else ∏ j ∈ range (k + (m - 1) / 2), ((n : ℝ) - 2 * j))) •
        ((√(euclideanNormSq x))⁻¹ • cliffordVectorZPow x ((n : ℤ) - (2 * k + m - 2)) *
          cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) := by
  obtain ⟨M, hM⟩ := id hm
  have hK : k + (m - 1) / 2 = k + M := by omega
  refine isNormalCKExtension_of_slice_I hm (q := (n : ℤ) + 1) (p := n)
    (c := (-1) ^ (k + (m - 1) / 2) * ((2 * k + m - 1)‼ : ℝ) *
      (if Even n then ∏ j ∈ Icc 1 (k + (m - 1) / 2), ((n : ℝ) - (2 * j - 1))
        else ∏ j ∈ range (k + (m - 1) / 2), ((n : ℝ) - 2 * j)))
    (by fun_prop : Differentiable ℂ fun z : ℂ => I * z ^ n).differentiableOn hP
    (fun σ _ => by
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast,
        pow_succ, mul_pow]; ring) (fun x hx => ?_) (fun h => ?_) (fun h => ?_)
  · have hr := (sqrt_euclideanNormSq_pos hx).ne'
    rw [cliffordVectorZPow_eq hx, ← smul_assoc, smul_eq_mul, ← zpow_neg_one, ← zpow_add₀ hr, hK]
    subst hM
    congr 4 <;> push_cast <;> ring_nf
  · rw [hK] at h ⊢
    have he := even_of_I_zpow_re_ne_zero h
    have hn : ¬ Even n := fun hn => by
      obtain ⟨i, rfl⟩ := hn; obtain ⟨j, hj⟩ := he; omega
    rw [ite_eq_right hn]
    push_cast
    ring
  · rw [hK] at h ⊢
    have ho := odd_of_I_zpow_im_ne_zero h
    have hn : Even n := by
      rcases Nat.even_or_odd n with hn | ⟨i, rfl⟩
      · exact hn
      · obtain ⟨j, hj⟩ := ho; omega
    rw [ite_eq_left hn, prod_Icc_sub_odd]
    push_cast
    ring

/-- **[DBPS14, Lemma 1], `Ft[z⁻ⁿ, Pₖ]`**, `n ≥ 1`: on `x ≠ 0`,
`Ft[z⁻ⁿ, Pₖ] = (2k + m − 1)!! c_{3,n} CK[x^{−(n+2k+m−1)} Pₖ]`, with
`c_{3,n} = (n + 2k + m − 3)!!/(n − 2)!!` for even `n` and `(n + 2k + m − 2)!!/(n − 1)!!` for odd `n`. -/
theorem isNormalCKExtension_fueterTransform_inv_pow (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {n : ℕ} (hn : 1 ≤ n) :
    IsNormalCKExtension (fueterTransform m k (fun z => (z ^ n)⁻¹) P)
      (fun x => (((2 * k + m - 1)‼ : ℝ) *
          (if Even n then ((n + 2 * k + m - 3)‼ : ℝ) / ((n - 2)‼ : ℝ)
            else ((n + 2 * k + m - 2)‼ : ℝ) / ((n - 1)‼ : ℝ))) •
        (cliffordVectorZPow x (-((n : ℤ) + 2 * k + m - 1)) * cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) := by
  obtain ⟨M, hM⟩ := id hm
  have hK : k + (m - 1) / 2 = k + M := by omega
  have hf : DifferentiableOn ℂ (fun z : ℂ => (z ^ n)⁻¹) {z : ℂ | 0 < z.im} :=
    ((differentiable_pow n).differentiableOn).inv fun z hz =>
      pow_ne_zero _ fun h => by simp [h] at hz
  refine isNormalCKExtension_of_slice_I hm (q := -(n : ℤ)) (p := -(n : ℤ))
    (c := ((2 * k + m - 1)‼ : ℝ) *
      (if Even n then ((n + 2 * k + m - 3)‼ : ℝ) / ((n - 2)‼ : ℝ)
        else ((n + 2 * k + m - 2)‼ : ℝ) / ((n - 1)‼ : ℝ))) hf hP
    (fun σ _ => by rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_pow, mul_inv, mul_comm])
    (fun x hx => ?_) (fun h => ?_) (fun h => ?_)
  · rw [cliffordVectorZPow_eq hx, hK]
    subst hM
    congr 4 <;> push_cast <;> ring_nf
  · rw [hK] at h ⊢
    have he := even_of_I_zpow_re_ne_zero h
    have hn' : Even n := by
      rcases Nat.even_or_odd n with hn' | ⟨i, rfl⟩
      · exact hn'
      · obtain ⟨j, hj⟩ := he; omega
    rw [ite_eq_left hn', show n + 2 * k + m - 3 = n + 2 * (k + M) - 2 by omega,
      ← prod_add_two_mul_doubleFactorial hn (k + M)]
    have h0 : (((n - 2)‼ : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ∏ j ∈ range (k + M), (((-(n : ℤ) : ℤ) : ℝ) - 2 * (j : ℝ)) =
      ∏ j ∈ range (k + M), (-(n : ℝ) - 2 * j) by push_cast; rfl, prod_neg_sub]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · rw [hK] at h ⊢
    have ho := odd_of_I_zpow_im_ne_zero h
    have hn' : ¬ Even n := fun hn' => by
      obtain ⟨i, rfl⟩ := hn'; obtain ⟨j, hj⟩ := ho; omega
    rw [ite_eq_right hn', show n + 2 * k + m - 2 = (n + 1) + 2 * (k + M) - 2 by omega,
      show n - 1 = n + 1 - 2 by omega, ← prod_add_two_mul_doubleFactorial (by omega : 1 ≤ n + 1)]
    have h0 : (((n + 1 - 2)‼ : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ∏ j ∈ range (k + M), (((-(n : ℤ) : ℤ) : ℝ) - 2 * (j : ℝ) - 1) =
      ∏ j ∈ range (k + M), (-((n + 1 : ℕ) : ℝ) - 2 * j) by
        refine Finset.prod_congr rfl fun j _ => ?_; push_cast; ring, prod_neg_sub]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- **[DBPS14, Lemma 1], `Ft[iz⁻ⁿ, Pₖ]`**: on `x ≠ 0`,
`Ft[iz⁻ⁿ, Pₖ] = (2k + m − 1)!! c_{4,n} CK[x^{−(n+2k+m−2)}/r Pₖ]`, with
`c_{4,n} = (n + 2k + m − 2)!!/(n − 1)!!` for even `n` and `(n + 2k + m − 3)!!/(n − 2)!!` for odd `n`. -/
theorem isNormalCKExtension_fueterTransform_I_mul_inv_pow (hm : Odd m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) :
    IsNormalCKExtension (fueterTransform m k (fun z => I * (z ^ n)⁻¹) P)
      (fun x => (((2 * k + m - 1)‼ : ℝ) *
          (if Even n then ((n + 2 * k + m - 2)‼ : ℝ) / ((n - 1)‼ : ℝ)
            else ((n + 2 * k + m - 3)‼ : ℝ) / ((n - 2)‼ : ℝ))) •
        ((√(euclideanNormSq x))⁻¹ • cliffordVectorZPow x (-((n : ℤ) + 2 * k + m - 2)) *
          cliffordPolynomialRealize m P x))
      {x | x ≠ 0} (univ ×ˢ {x | x ≠ 0}) := by
  obtain ⟨M, hM⟩ := id hm
  have hK : k + (m - 1) / 2 = k + M := by omega
  have hf : DifferentiableOn ℂ (fun z : ℂ => I * (z ^ n)⁻¹) {z : ℂ | 0 < z.im} :=
    (((differentiable_pow n).differentiableOn).inv fun z hz =>
      pow_ne_zero _ fun h => by simp [h] at hz).const_mul I
  refine isNormalCKExtension_of_slice_I hm (q := 1 - (n : ℤ)) (p := -(n : ℤ))
    (c := ((2 * k + m - 1)‼ : ℝ) *
      (if Even n then ((n + 2 * k + m - 2)‼ : ℝ) / ((n - 1)‼ : ℝ)
        else ((n + 2 * k + m - 3)‼ : ℝ) / ((n - 2)‼ : ℝ))) hf hP
    (fun σ _ => by
      rw [zpow_sub₀ I_ne_zero, zpow_one, zpow_natCast, zpow_neg, zpow_natCast, mul_pow]
      field_simp)
    (fun x hx => ?_) (fun h => ?_) (fun h => ?_)
  · have hr := (sqrt_euclideanNormSq_pos hx).ne'
    rw [cliffordVectorZPow_eq hx, ← smul_assoc, smul_eq_mul, ← zpow_neg_one, ← zpow_add₀ hr, hK]
    subst hM
    congr 4 <;> push_cast <;> ring_nf
  · rw [hK] at h ⊢
    have he := even_of_I_zpow_re_ne_zero h
    have hn' : ¬ Even n := fun hn' => by
      obtain ⟨i, rfl⟩ := hn'; obtain ⟨j, hj⟩ := he; omega
    have hn : 1 ≤ n := by
      rcases Nat.even_or_odd n with h' | ⟨i, rfl⟩
      · exact absurd h' hn'
      · omega
    rw [ite_eq_right hn', show n + 2 * k + m - 3 = n + 2 * (k + M) - 2 by omega,
      ← prod_add_two_mul_doubleFactorial hn (k + M)]
    have h0 : (((n - 2)‼ : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ∏ j ∈ range (k + M), (((-(n : ℤ) : ℤ) : ℝ) - 2 * (j : ℝ)) =
      ∏ j ∈ range (k + M), (-(n : ℝ) - 2 * j) by push_cast; rfl, prod_neg_sub]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · rw [hK] at h ⊢
    have ho := odd_of_I_zpow_im_ne_zero h
    have hn' : Even n := by
      rcases Nat.even_or_odd n with hn' | ⟨i, rfl⟩
      · exact hn'
      · obtain ⟨j, hj⟩ := ho; omega
    rw [ite_eq_left hn', show n + 2 * k + m - 2 = (n + 1) + 2 * (k + M) - 2 by omega,
      show n - 1 = n + 1 - 2 by omega, ← prod_add_two_mul_doubleFactorial (by omega : 1 ≤ n + 1)]
    have h0 : (((n + 1 - 2)‼ : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show ∏ j ∈ range (k + M), (((-(n : ℤ) : ℤ) : ℝ) - 2 * (j : ℝ) - 1) =
      ∏ j ∈ range (k + M), (-((n + 1 : ℕ) : ℝ) - 2 * j) by
        refine Finset.prod_congr rfl fun j _ => ?_; push_cast; ring, prod_neg_sub]
    field_simp
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

end CliffordAnalysis
