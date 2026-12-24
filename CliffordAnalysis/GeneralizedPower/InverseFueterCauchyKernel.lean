/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterHigherOrder
public import ClassicalAnalysis.Calculus.VariableLimitIntegral
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal

/-!
# The Fueter primitive of the Cauchy kernel

[CPSS14, Example 1], p. 10: the inverse Fueter mapping theorem ([CPSS14, Theorem 3], (8)–(14))
recovers the Cauchy kernel `1/z` of the plane from its Fueter image. For odd `m = 2M + 1`,
`N = k + M`, `r = |x|`, `ω = x/r` and `Pₖ` homogeneous monogenic of degree `k`:

* `smoothCKLaplacian_iterate_radialAxialMul_inv` — the general formula quoted from [CPSS14]'s
  refs [12, 13]: off the axis,
  `Ft[1/z, Pₖ](x₀, x) = Δᴺ [(u + ωv) Pₖ] = (−1)ᴺ ((2N)!!)² (x₀ − x)/|x₀ + x|^{2N+2} Pₖ(x)`,
  read off the closed form of [PS10, Theorem 2] (`GeneralizedPower/FueterHigherOrder.lean`)
  with `(t₁⁻¹∂ₜ₁)ʲ (t₀/ρ) = (−2)ʲ j! t₀/ρʲ⁺¹` and `(∂ₜ₁ t₁⁻¹)ʲ (−t₁/ρ) = −(−2)ʲ j! t₁/ρʲ⁺¹`,
  `ρ = t₀² + t₁²`.

The case `k = 0`, `m = 5` (`N = 2`, `K₂ = 1/(2N ((2N − 2)!!)²) = 1/16`), with
`A(x₀, r) = x₀/(x₀² + r²)³` and `B(x₀, r) = −r/(x₀² + r²)³`, as real identities:

* `cauchyKernelExample_vekua` — `A`, `B` solve the Vekua-type system (2),
  `∂ₓ₀A − ∂ᵣB = (4/r) B`, `∂ₓ₀B + ∂ᵣA = 0`;
* `radialAxialMul_cauchyKernelExample` — `H = A + ωB = Ft[1/z, 1]/64`;
* `cauchyKernelExample_alpha₀`, `cauchyKernelExample_alpha₁`, `cauchyKernelExample_beta₀`,
  `cauchyKernelExample_beta₁` — `β₀ = −(x₀² + 2c²)/(64(x₀² + c²)²)`, `α₀ = −x₀β₀`,
  `β₁ = 1/(64(x₀² + c²)²)`, `α₁ = −x₀β₁` satisfy (10) (`j = 0, 1`), (11) (`j = 0`) and (12),
  each stated in the general shape of [CPSS14, Theorem 3] specialised to `N = 2`;
* `cauchyKernelExample_integral₁`, `cauchyKernelExample_integral₂` (and the `_apply` forms with
  `A`, `B` evaluated at `(x₀, s)`) — the integrals (13), (14):
  `I₁ = (r² − c²)² x₀/(4(x₀² + r²)(x₀² + c²)²)`, `I₂ = −(r² − c²)² r/(4(x₀² + r²)(x₀² + c²)²)`;
* `cauchyKernelExample_u`, `cauchyKernelExample_v` — (8), (9):
  `u = K₂ I₁ + α₀ + α₁ r² = x₀/(64(x₀² + r²))`, `v = K₂ I₂ + β₀ r + β₁ r³ = −r/(64(x₀² + r²))`,
  i.e. `h(z) = 1/(64 z)`.

All printed values agree with the computations here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Partial derivatives along the coordinate lines -/

/-- `d/dy [C/(a² + y²)ⁿ⁺¹] = −2(n + 1) C y/(a² + y²)ⁿ⁺²`. -/
private theorem hasDerivAt_div_pow (C a y : ℝ) (hρ : a ^ 2 + y ^ 2 ≠ 0) (n : ℕ) :
    HasDerivAt (fun y => C / (a ^ 2 + y ^ 2) ^ (n + 1))
      (-(2 * (n + 1)) * C * y / (a ^ 2 + y ^ 2) ^ (n + 2)) y := by
  have h0 : HasDerivAt (fun y => a ^ 2 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (a ^ 2)
  have h2 := (hasDerivAt_const y C).fun_div (h0.fun_pow (n + 1)) (pow_ne_zero _ hρ)
  convert h2 using 1
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-! ## The iterates `Dᴺ u`, `D̄ᴺ v` for `h(z) = 1/z` -/

/-- The upper half plane, as a set of `Fin 2 → ℝ`. -/
private abbrev upperPlane : Set (Fin 2 → ℝ) := planeToC ⁻¹' {z : ℂ | 0 < z.im}

private theorem isOpen_upperPlane : IsOpen upperPlane :=
  isOpen_preimage_planeToC (isOpen_lt continuous_const Complex.continuous_im)

private theorem mem_upperPlane {t : Fin 2 → ℝ} : t ∈ upperPlane ↔ 0 < t 1 := by
  simp [upperPlane, planeToC]

private theorem rho_ne_zero {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) : t 0 ^ 2 + t 1 ^ 2 ≠ 0 := by
  positivity

/-- `Dʲ u = (−2)ʲ j! t₀/ρʲ⁺¹`, `ρ = t₀² + t₁²`. -/
private def invPowRe (j : ℕ) (t : Fin 2 → ℝ) : ℝ :=
  (-2) ^ j * j ! * t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ (j + 1)

/-- `D̄ʲ v = −(−2)ʲ j! t₁/ρʲ⁺¹`. -/
private def invPowIm (j : ℕ) (t : Fin 2 → ℝ) : ℝ :=
  -((-2) ^ j * j ! * t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ (j + 1))

private theorem holPlaneRe_inv (t : Fin 2 → ℝ) : holPlaneRe (fun z => z⁻¹) t = invPowRe 0 t := by
  simp [holPlaneRe, invPowRe, planeToC, Complex.inv_re, Complex.normSq_apply]
  ring

private theorem holPlaneIm_inv (t : Fin 2 → ℝ) : holPlaneIm (fun z => z⁻¹) t = invPowIm 0 t := by
  simp [holPlaneIm, invPowIm, planeToC, Complex.inv_im, Complex.normSq_apply]
  ring

private theorem invCoordDeriv_iterate_holPlaneRe_inv (j : ℕ) :
    EqOn ((invCoordDeriv 1)^[j] (holPlaneRe fun z => z⁻¹)) (invPowRe j) upperPlane := by
  induction j with
  | zero => exact fun t _ => holPlaneRe_inv t
  | succ j ih =>
    intro t ht
    have h1 : t 1 ≠ 0 := (mem_upperPlane.1 ht).ne'
    have hρ := rho_ne_zero h1
    rw [Function.iterate_succ_apply', invCoordDeriv, coordDeriv_congr isOpen_upperPlane 1 ih ht]
    have hd : DifferentiableAt ℝ (invPowRe j) t := by
      unfold invPowRe; fun_prop (disch := exact pow_ne_zero _ hρ)
    have hl : (fun y => invPowRe j (Function.update t 1 y)) =
        fun y => (-2) ^ j * j ! * t 0 / (t 0 ^ 2 + y ^ 2) ^ (j + 1) := by
      funext y; simp [invPowRe]
    rw [coordDeriv_eq_of_hasDerivAt 1 hd (by rw [hl]; exact hasDerivAt_div_pow _ _ _ hρ j)]
    simp only [invPowRe, Nat.factorial_succ]
    field_simp
    push_cast
    ring

private theorem derivInvCoord_iterate_holPlaneIm_inv (j : ℕ) :
    EqOn ((derivInvCoord 1)^[j] (holPlaneIm fun z => z⁻¹)) (invPowIm j) upperPlane := by
  induction j with
  | zero => exact fun t _ => holPlaneIm_inv t
  | succ j ih =>
    intro t ht
    have h1 : t 1 ≠ 0 := (mem_upperPlane.1 ht).ne'
    have hρ := rho_ne_zero h1
    have he : EqOn (fun s => (derivInvCoord 1)^[j] (holPlaneIm fun z => z⁻¹) s / s 1)
        (fun s => -((-2) ^ j * j !) / (s 0 ^ 2 + s 1 ^ 2) ^ (j + 1)) upperPlane := by
      intro s hs
      have hs1 : s 1 ≠ 0 := (mem_upperPlane.1 hs).ne'
      simp only [ih hs, invPowIm]
      field_simp
    rw [Function.iterate_succ_apply', derivInvCoord, coordDeriv_congr isOpen_upperPlane 1 he ht]
    have hd : DifferentiableAt ℝ
        (fun s : Fin 2 → ℝ => -((-2) ^ j * j !) / (s 0 ^ 2 + s 1 ^ 2) ^ (j + 1)) t := by
      fun_prop (disch := exact pow_ne_zero _ hρ)
    have hl : (fun y => (fun s : Fin 2 → ℝ => -((-2) ^ j * j !) / (s 0 ^ 2 + s 1 ^ 2) ^ (j + 1))
        (Function.update t 1 y)) =
        fun y => -((-2) ^ j * j ! : ℝ) / (t 0 ^ 2 + y ^ 2) ^ (j + 1) := by
      funext y; simp
    rw [coordDeriv_eq_of_hasDerivAt 1 hd (by rw [hl]; exact hasDerivAt_div_pow _ _ _ hρ j)]
    simp only [invPowIm, Nat.factorial_succ]
    field_simp
    push_cast
    ring

private theorem differentiableOn_inv_upper :
    DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {z : ℂ | 0 < z.im} :=
  differentiableOn_id.inv fun z hz h => by simp [h] at hz

private theorem coeff_smul_eq {A : Type*} [Ring A] [Algebra ℝ A] {a b c x₀ : ℝ} (X : A)
    (ha : a = c * x₀) (hb : b = -c) : a • (1 : A) + b • X = c • (algebraMap ℝ A x₀ - X) := by
  subst ha hb
  rw [Algebra.algebraMap_eq_smul_one]
  module

/-- **[CPSS14, Example 1], p. 10** (from its refs [12, 13]): for odd `m = 2M + 1`,
`N = k + M` and `Pₖ` homogeneous monogenic of degree `k`, off the axis,
`Ft[1/z, Pₖ](x₀, x) = Δᴺ [(u + ωv) Pₖ] = (−1)ᴺ ((2N)!!)² (x₀ − x)/|x₀ + x|^{2N+2} Pₖ(x)`,
`u + iv = 1/z`; `(2N)!! = (2k + m − 1)!!` and `2N + 2 = 2k + m + 1`. -/
theorem smoothCKLaplacian_iterate_radialAxialMul_inv {M k : ℕ}
    {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k)
    {p : ℝ × EuclideanPoint (2 * M + 1)} (hp : p.2 ≠ 0) :
    smoothCKLaplacian^[k + M] (radialAxialMul (2 * M + 1) (holPlaneRe fun z => z⁻¹)
        (holPlaneIm fun z => z⁻¹) (cliffordPolynomialRealize (2 * M + 1) P)) p =
      ((-1) ^ (k + M) * ((2 * (k + M))‼ : ℝ) ^ 2 /
          (p.1 ^ 2 + euclideanNormSq p.2) ^ (k + M + 1)) •
        (ckParavectorConj p * cliffordPolynomialRealize (2 * M + 1) P p.2) := by
  have hΞc : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hf := differentiableOn_inv_upper
  have h := smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann isOpen_upperPlane
    (fun t ht => mem_upperPlane.1 ht) hP (contDiffOn_holPlaneRe hΞc hf)
    (contDiffOn_holPlaneIm hΞc hf) (p := 0)
    (fun t ht => by simpa using (holPlane_cauchyRiemann hΞc hf ht).1)
    (fun t ht => by simpa using (holPlane_cauchyRiemann hΞc hf ht).2)
  have hn : 0 < euclideanNormSq p.2 :=
    (euclideanNormSq_nonneg _).lt_of_ne' fun h => hp (euclideanNormSq_eq_zero_iff.1 h)
  have hr : 0 < Real.sqrt (euclideanNormSq p.2) := Real.sqrt_pos.2 hn
  have hpΞ : p ∈ radialAxialDomain (2 * M + 1) upperPlane := mem_upperPlane.2 (by simpa using hr)
  rw [zero_add] at h
  rw [h hpΞ, radialAxialMul, Function.iterate_zero_apply, Function.iterate_zero_apply,
    invCoordDeriv_iterate_holPlaneRe_inv _ hpΞ, derivInvCoord_iterate_holPlaneIm_inv _ hpΞ,
    smul_smul, ← smul_mul_assoc]
  congr 1
  rw [ckParavectorConj]
  refine coeff_smul_eq _ ?_ ?_
  all_goals
    simp only [invPowRe, invPowIm, Matrix.cons_val_zero, Matrix.cons_val_one,
      lemmaTwoCoeff_two_mul_self, Nat.choose_self, Nat.doubleFactorial_two_mul,
      Real.sq_sqrt hn.le, neg_pow (2 : ℝ)]
    field_simp
    push_cast
    ring

/-! ## Example 1 for `k = 0`, `m = 5`: the Vekua system and `H = Ft[1/z, 1]/64` -/

/-- `∂ᵢf(s)` from a closed form of `f` along the `i`-th coordinate line. -/
private theorem coordDeriv_of_line {f : (Fin 2 → ℝ) → ℝ} {s : Fin 2 → ℝ} (i : Fin 2)
    (hf : DifferentiableAt ℝ f s) (g : ℝ → ℝ) (hl : ∀ y, f (Function.update s i y) = g y)
    {D : ℝ} (hg : HasDerivAt g D (s i)) : coordDeriv i f s = D :=
  coordDeriv_eq_of_hasDerivAt i hf (by rw [funext hl]; exact hg)

/-- `d/dy [C y/(a² + y²)ⁿ⁺¹] = C (a² + y² − 2(n + 1) y²)/(a² + y²)ⁿ⁺²`. -/
private theorem hasDerivAt_mul_div_pow (C a y : ℝ) (hρ : a ^ 2 + y ^ 2 ≠ 0) (n : ℕ) :
    HasDerivAt (fun y => C * y / (a ^ 2 + y ^ 2) ^ (n + 1))
      (C * (a ^ 2 + y ^ 2 - 2 * (n + 1) * y ^ 2) / (a ^ 2 + y ^ 2) ^ (n + 2)) y := by
  have h0 : HasDerivAt (fun y => a ^ 2 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (a ^ 2)
  have h2 := ((hasDerivAt_id' y).const_mul C).fun_div (h0.fun_pow (n + 1)) (pow_ne_zero _ hρ)
  convert h2 using 1
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast
  ring

/-- **[CPSS14, Example 1], p. 10**, the Vekua-type system (2) for `k = 0`, `m = 5`
(`2k + m − 1 = 4`): `A = x₀/(x₀² + r²)³`, `B = −r/(x₀² + r²)³` satisfy
`∂ₓ₀A − ∂ᵣB = (4/r) B` and `∂ₓ₀B + ∂ᵣA = 0` off the axis, `t = (x₀, r)`. -/
theorem cauchyKernelExample_vekua {t : Fin 2 → ℝ} (ht : t 1 ≠ 0) :
    coordDeriv 0 (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t -
        coordDeriv 1 (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t =
      (2 * 0 + 5 - 1 : ℝ) / t 1 * (-t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ∧
    coordDeriv 0 (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t +
        coordDeriv 1 (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t = 0 := by
  have hρ := rho_ne_zero ht
  have hρ' : t 1 ^ 2 + t 0 ^ 2 ≠ 0 := by rwa [add_comm]
  have hA : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t := by
    fun_prop (disch := exact pow_ne_zero _ hρ)
  have hB : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) t := by
    fun_prop (disch := exact pow_ne_zero _ hρ)
  rw [coordDeriv_of_line 0 hA (fun y => 1 * y / (t 1 ^ 2 + y ^ 2) ^ (2 + 1))
      (fun y => by simp; ring) (hasDerivAt_mul_div_pow 1 (t 1) (t 0) hρ' 2),
    coordDeriv_of_line 1 hB (fun y => -1 * y / (t 0 ^ 2 + y ^ 2) ^ (2 + 1))
      (fun y => by simp) (hasDerivAt_mul_div_pow (-1) (t 0) (t 1) hρ 2),
    coordDeriv_of_line 0 hB (fun y => -t 1 / (t 1 ^ 2 + y ^ 2) ^ (2 + 1))
      (fun y => by simp; ring) (hasDerivAt_div_pow (-t 1) (t 1) (t 0) hρ' 2),
    coordDeriv_of_line 1 hA (fun y => t 0 / (t 0 ^ 2 + y ^ 2) ^ (2 + 1))
      (fun y => by simp) (hasDerivAt_div_pow (t 0) (t 0) (t 1) hρ 2)]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **[CPSS14, Example 1], p. 10**, `k = 0`, `m = 5`: off the axis,
`H = A + ωB = (x₀ − x)/|x₀ + x|⁶` is `Ft[1/z, 1]/64`
(`smoothCKLaplacian_iterate_radialAxialMul_inv` with `N = 2`, `((2N)!!)² = 64`). -/
theorem radialAxialMul_cauchyKernelExample {p : ℝ × EuclideanPoint 5} (hp : p.2 ≠ 0) :
    radialAxialMul 5 (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3)
        (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) (fun _ => 1) p =
      (1 / 64 : ℝ) • smoothCKLaplacian^[2] (radialAxialMul 5 (holPlaneRe fun z => z⁻¹)
        (holPlaneIm fun z => z⁻¹) (cliffordPolynomialRealize 5 1)) p := by
  have h : smoothCKLaplacian^[2] (radialAxialMul 5 (holPlaneRe fun z => z⁻¹)
        (holPlaneIm fun z => z⁻¹) (cliffordPolynomialRealize 5 1)) p = _ :=
    smoothCKLaplacian_iterate_radialAxialMul_inv (M := 2) (k := 0)
      one_mem_homogeneousMonogenicSubmodule hp
  have hn : 0 < euclideanNormSq p.2 :=
    (euclideanNormSq_nonneg _).lt_of_ne' fun h => hp (euclideanNormSq_eq_zero_iff.1 h)
  have hr : 0 < Real.sqrt (euclideanNormSq p.2) := Real.sqrt_pos.2 hn
  rw [h, cliffordPolynomialRealize_one, mul_one, smul_smul, radialAxialMul, mul_one, smul_smul,
    ckParavectorConj]
  refine coeff_smul_eq _ ?_ ?_
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sq_sqrt hn.le,
      Nat.doubleFactorial_two_mul]
    norm_num
    field_simp

/-! ## Example 1, `k = 0`, `m = 5`: the coefficients `αⱼ`, `βⱼ` and the equations (10)–(12) -/

section Coefficients

variable {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ)
include hc

private theorem hasDerivAt_beta₀ : HasDerivAt
    (fun x => -(x ^ 2 + 2 * c ^ 2) / (64 * (x ^ 2 + c ^ 2) ^ 2))
    (2 * x₀ * (x₀ ^ 2 + 3 * c ^ 2) / (64 * (x₀ ^ 2 + c ^ 2) ^ 3)) x₀ := by
  have hS : x₀ ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h0 : HasDerivAt (fun x => x ^ 2 + c ^ 2) (2 * x₀) x₀ := by
    simpa using (hasDerivAt_pow 2 x₀).add_const (c ^ 2)
  have hn := ((hasDerivAt_pow 2 x₀).add_const (2 * c ^ 2)).fun_neg
  have h := hn.fun_div ((h0.fun_pow 2).const_mul 64) (by positivity)
  convert h using 1
  field_simp
  ring

private theorem hasDerivAt_beta₁ : HasDerivAt (fun x => 1 / (64 * (x ^ 2 + c ^ 2) ^ 2))
    (-(4 * x₀) / (64 * (x₀ ^ 2 + c ^ 2) ^ 3)) x₀ := by
  have hS : x₀ ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h0 : HasDerivAt (fun x => x ^ 2 + c ^ 2) (2 * x₀) x₀ := by
    simpa using (hasDerivAt_pow 2 x₀).add_const (c ^ 2)
  have h := (hasDerivAt_const x₀ (1 : ℝ)).fun_div ((h0.fun_pow 2).const_mul 64) (by positivity)
  convert h using 1
  field_simp
  ring

/-- **[CPSS14, Example 1], p. 10**, equation (10) for `N = 2`, `j = 0`: `α₀ = −x₀β₀`,
`β₀ = −(x₀² + 2c²)/(64(x₀² + c²)²)` satisfy
`α₀' − β₀ = (−1)^{N−j−1} K_N C(N − 1, j) c^{2(N−j)−1} B(x₀, c) = −K₂ c³ B(x₀, c)`,
`K_N = 1/(2N ((2N − 2)!!)²)`, `B(x₀, r) = −r/(x₀² + r²)³`. -/
theorem cauchyKernelExample_alpha₀ : HasDerivAt
    (fun x => -x * (-(x ^ 2 + 2 * c ^ 2) / (64 * (x ^ 2 + c ^ 2) ^ 2)))
    ((2 * 0 + 1) * (-(x₀ ^ 2 + 2 * c ^ 2) / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) +
      (-1) ^ (2 - 0 - 1) * (1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) * ((2 - 1).choose 0 : ℝ) *
        c ^ (2 * (2 - 0) - 1) *
          (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ := by
  have hS : x₀ ^ 2 + c ^ 2 ≠ 0 := by positivity
  convert (hasDerivAt_neg x₀).fun_mul (hasDerivAt_beta₀ hc x₀) using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.doubleFactorial]
  norm_num
  field_simp
  ring

/-- **[CPSS14, Example 1], p. 10**, equation (10) for `N = 2`, `j = 1`: `α₁ = −x₀β₁`,
`β₁ = 1/(64(x₀² + c²)²)` satisfy `α₁' − 3β₁ = K₂ c B(x₀, c)`. -/
theorem cauchyKernelExample_alpha₁ : HasDerivAt
    (fun x => -x * (1 / (64 * (x ^ 2 + c ^ 2) ^ 2)))
    ((2 * 1 + 1) * (1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) +
      (-1) ^ (2 - 1 - 1) * (1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) * ((2 - 1).choose 1 : ℝ) *
        c ^ (2 * (2 - 1) - 1) *
          (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ := by
  have hS : x₀ ^ 2 + c ^ 2 ≠ 0 := by positivity
  convert (hasDerivAt_neg x₀).fun_mul (hasDerivAt_beta₁ hc x₀) using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.doubleFactorial]
  norm_num
  field_simp
  ring

/-- **[CPSS14, Example 1], p. 10**, equation (11) for `N = 2`, `j = 0`:
`β₀' + 2α₁ = (−1)^{N−j} K_N C(N − 1, j) c^{2(N−j−1)} A(x₀, c) = K₂ c² A(x₀, c)`,
`A(x₀, r) = x₀/(x₀² + r²)³`. -/
theorem cauchyKernelExample_beta₀ : HasDerivAt
    (fun x => -(x ^ 2 + 2 * c ^ 2) / (64 * (x ^ 2 + c ^ 2) ^ 2))
    (-(2 * (0 + 1)) * (-x₀ * (1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2))) +
      (-1) ^ (2 - 0) * (1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) * ((2 - 1).choose 0 : ℝ) *
        c ^ (2 * (2 - 0 - 1)) *
          (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ := by
  have hS : x₀ ^ 2 + c ^ 2 ≠ 0 := by positivity
  convert hasDerivAt_beta₀ hc x₀ using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.doubleFactorial]
  norm_num
  field_simp
  ring

/-- **[CPSS14, Example 1], p. 10**, equation (12) for `N = 2`: `β₁' = −K₂ A(x₀, c)`. -/
theorem cauchyKernelExample_beta₁ : HasDerivAt (fun x => 1 / (64 * (x ^ 2 + c ^ 2) ^ 2))
    (-(1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2)) *
      (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![x₀, c]) x₀ := by
  have hS : x₀ ^ 2 + c ^ 2 ≠ 0 := by positivity
  convert hasDerivAt_beta₁ hc x₀ using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.doubleFactorial]
  norm_num
  field_simp
  ring

end Coefficients

/-! ## Example 1, `k = 0`, `m = 5`: the integrals (13), (14) and the Fueter primitive -/

section Integrals

open intervalIntegral

/-- `∫_c^r t (r² − t²)/(x₀² + t²)³ dt = (r² − c²)²/(4(x₀² + r²)(x₀² + c²)²)`, the primitive being
`−(x₀² + r²)/(4(x₀² + t²)²) + 1/(2(x₀² + t²))`. -/
private theorem integral_kernel {x₀ c r : ℝ} (h : ∀ t ∈ uIcc c r, x₀ ^ 2 + t ^ 2 ≠ 0) :
    ∫ t in c..r, t * (r ^ 2 - t ^ 2) / (x₀ ^ 2 + t ^ 2) ^ 3 =
      (r ^ 2 - c ^ 2) ^ 2 / (4 * (x₀ ^ 2 + r ^ 2) * (x₀ ^ 2 + c ^ 2) ^ 2) := by
  have hR := h r right_mem_uIcc
  have hS := h c left_mem_uIcc
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => (-(x₀ ^ 2 + r ^ 2) / 4) /
      (x₀ ^ 2 + t ^ 2) ^ (1 + 1) + (1 / 2) / (x₀ ^ 2 + t ^ 2) ^ (0 + 1))]
  · field_simp
    ring
  · intro t ht
    convert (hasDerivAt_div_pow _ x₀ t (h t ht) 1).add (hasDerivAt_div_pow _ x₀ t (h t ht) 0)
      using 1
    have := h t ht
    field_simp
    push_cast
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => pow_ne_zero _ (h t ht)

/-- `x₀² + t² ≠ 0` on `[c, r]` when `x₀ ≠ 0` or `c, r > 0`. -/
private theorem ne_zero_of_or {x₀ c r : ℝ} (h : x₀ ≠ 0 ∨ 0 < c ∧ 0 < r) :
    ∀ t ∈ uIcc c r, x₀ ^ 2 + t ^ 2 ≠ 0 := by
  intro t ht
  rcases h with h | ⟨hc, hr⟩
  · positivity
  · have : 0 < t := by rcases mem_uIcc.1 ht with h' | h' <;> linarith [h'.1]
    positivity

/-- **[CPSS14, Example 1], p. 10**, the integral (13) for `k = 0`, `m = 5` (`N = 2`):
`I₁(x₀, r) = ∫_c^r t (r² − t²)^{N−1} A(x₀, t) dt = (r² − c²)² x₀/(4(x₀² + r²)(x₀² + c²)²)`,
`A(x₀, t) = x₀/(x₀² + t²)³`, for all real `x₀`, `c`, `r` (for `x₀ = 0` both sides vanish). -/
theorem cauchyKernelExample_integral₁ (x₀ c r : ℝ) :
    ∫ t in c..r, t * (r ^ 2 - t ^ 2) ^ (2 - 1) * (x₀ / (x₀ ^ 2 + t ^ 2) ^ 3) =
      (r ^ 2 - c ^ 2) ^ 2 * x₀ / (4 * (x₀ ^ 2 + r ^ 2) * (x₀ ^ 2 + c ^ 2) ^ 2) := by
  rcases eq_or_ne x₀ 0 with hx | hx
  · simp [hx]
  have h : ∀ t ∈ uIcc c r, x₀ ^ 2 + t ^ 2 ≠ 0 := ne_zero_of_or (Or.inl hx)
  have he : (fun t => t * (r ^ 2 - t ^ 2) ^ (2 - 1) * (x₀ / (x₀ ^ 2 + t ^ 2) ^ 3)) =
      fun t => x₀ * (t * (r ^ 2 - t ^ 2) / (x₀ ^ 2 + t ^ 2) ^ 3) := by
    funext t; rw [pow_one]; ring
  rw [he, integral_const_mul, integral_kernel h]
  ring

/-- **[CPSS14, Example 1], p. 10**, the integral (14) for `k = 0`, `m = 5` (`N = 2`):
`I₂(x₀, r) = r ∫_c^r (r² − t²)^{N−1} B(x₀, t) dt = −(r² − c²)² r/(4(x₀² + r²)(x₀² + c²)²)`,
`B(x₀, t) = −t/(x₀² + t²)³`, when `x₀ ≠ 0` or `c, r > 0` (the integrand is then continuous on
`[c, r]`). -/
theorem cauchyKernelExample_integral₂ {x₀ c r : ℝ} (h : x₀ ≠ 0 ∨ 0 < c ∧ 0 < r) :
    r * ∫ t in c..r, (r ^ 2 - t ^ 2) ^ (2 - 1) * (-t / (x₀ ^ 2 + t ^ 2) ^ 3) =
      -(r ^ 2 - c ^ 2) ^ 2 * r / (4 * (x₀ ^ 2 + r ^ 2) * (x₀ ^ 2 + c ^ 2) ^ 2) := by
  have he : (fun t => (r ^ 2 - t ^ 2) ^ (2 - 1) * (-t / (x₀ ^ 2 + t ^ 2) ^ 3)) =
      fun t => -(t * (r ^ 2 - t ^ 2) / (x₀ ^ 2 + t ^ 2) ^ 3) := by
    funext t; rw [pow_one]; ring
  rw [he, intervalIntegral.integral_neg, integral_kernel (ne_zero_of_or h)]
  ring

/-- **[CPSS14, Example 1], p. 10**, (13) with `A` applied to `(x₀, s)`: for `t = (x₀, r)`,
`I₁(t) = ∫_c^{t₁} s (t₁² − s²)^{N−1} A(t₀, s) ds`. -/
theorem cauchyKernelExample_integral₁_apply (c : ℝ) (t : Fin 2 → ℝ) :
    ∫ s in c..t 1, s * (t 1 ^ 2 - s ^ 2) ^ (2 - 1) *
        (fun t : Fin 2 → ℝ => t 0 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![t 0, s] =
      (t 1 ^ 2 - c ^ 2) ^ 2 * t 0 / (4 * (t 0 ^ 2 + t 1 ^ 2) * (t 0 ^ 2 + c ^ 2) ^ 2) := by
  simpa using cauchyKernelExample_integral₁ (t 0) c (t 1)

/-- **[CPSS14, Example 1], p. 10**, (14) with `B` applied to `(x₀, s)`, for `t = (x₀, r)`. -/
theorem cauchyKernelExample_integral₂_apply {c : ℝ} {t : Fin 2 → ℝ}
    (h : t 0 ≠ 0 ∨ 0 < c ∧ 0 < t 1) :
    t 1 * ∫ s in c..t 1, (t 1 ^ 2 - s ^ 2) ^ (2 - 1) *
        (fun t : Fin 2 → ℝ => -t 1 / (t 0 ^ 2 + t 1 ^ 2) ^ 3) ![t 0, s] =
      -(t 1 ^ 2 - c ^ 2) ^ 2 * t 1 / (4 * (t 0 ^ 2 + t 1 ^ 2) * (t 0 ^ 2 + c ^ 2) ^ 2) := by
  simpa using cauchyKernelExample_integral₂ h

/-- **[CPSS14, Example 1], p. 10**, (8) for `k = 0`, `m = 5`:
`u = K₂ I₁ + α₀ + α₁ r² = x₀/(64(x₀² + r²))`, `K₂ = 1/(2N ((2N − 2)!!)²) = 1/16`,
for all real `x₀`, `c`, `r`. -/
theorem cauchyKernelExample_u (x₀ c r : ℝ) :
    1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2) *
        (∫ t in c..r, t * (r ^ 2 - t ^ 2) ^ (2 - 1) * (x₀ / (x₀ ^ 2 + t ^ 2) ^ 3)) +
      (-x₀ * (-(x₀ ^ 2 + 2 * c ^ 2) / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) * r ^ (2 * 0) +
        -x₀ * (1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2)) * r ^ (2 * 1)) =
      x₀ / (64 * (x₀ ^ 2 + r ^ 2)) := by
  rw [cauchyKernelExample_integral₁]
  rcases eq_or_ne x₀ 0 with hx | hx
  · simp [hx]
  have hR : x₀ ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hS : x₀ ^ 2 + c ^ 2 ≠ 0 := by positivity
  simp only [Nat.doubleFactorial]
  norm_num
  field_simp
  ring

/-- **[CPSS14, Example 1], p. 10**, (9) for `k = 0`, `m = 5`:
`v = K₂ I₂ + β₀ r + β₁ r³ = −r/(64(x₀² + r²))`, when `x₀ ≠ 0` or `c, r > 0`; with
`cauchyKernelExample_u`, `u + iv = 1/(64 z)`, the Cauchy kernel up to the factor `1/64`. -/
theorem cauchyKernelExample_v {x₀ c r : ℝ} (h : x₀ ≠ 0 ∨ 0 < c ∧ 0 < r) :
    1 / (2 * 2 * ((2 * 2 - 2)‼ : ℝ) ^ 2) *
        (r * ∫ t in c..r, (r ^ 2 - t ^ 2) ^ (2 - 1) * (-t / (x₀ ^ 2 + t ^ 2) ^ 3)) +
      (-(x₀ ^ 2 + 2 * c ^ 2) / (64 * (x₀ ^ 2 + c ^ 2) ^ 2) * r ^ (2 * 0 + 1) +
        1 / (64 * (x₀ ^ 2 + c ^ 2) ^ 2) * r ^ (2 * 1 + 1)) =
      -r / (64 * (x₀ ^ 2 + r ^ 2)) := by
  rw [cauchyKernelExample_integral₂ h]
  have hR := ne_zero_of_or h r right_mem_uIcc
  have hS := ne_zero_of_or h c left_mem_uIcc
  simp only [Nat.doubleFactorial]
  norm_num
  field_simp
  ring

end Integrals

end CliffordAnalysis
