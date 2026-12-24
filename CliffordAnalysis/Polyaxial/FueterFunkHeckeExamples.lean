/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.FueterFunkHecke

/-!
# Examples of the Fueter–Funk–Hecke mapping

[PS15, Remark 2 and p. 11]: the five worked examples of `Ft_{p,q}[h, Pₖ, Pℓ]`
(`Polyaxial/FueterFunkHecke.lean`), all with `q = 3`, `ℓ = 0`, `Pℓ = 1`, read off the closed form
`fueterFunkHecke_eqOn`. With `x`, `y` the two vector blocks in `Cl_{0,p+3}`, `r = |x|`, `ρ = |y|`,
`ω = x/r`, `ν = y/ρ` and `Ω = {(x, y) : (r, ρ) ∈ Ξ}`, `Ξ` the upper half plane (with `Im z ≠ 1`
for the third example), and `P₁` homogeneous monogenic of degree `1` with even values:

* `fueterFunkHecke_three_three_I_mul` — `Ft_{3,3}[iz, 1, 1] = −4 (1/ρ − x y/(3ρ³))`;
* `fueterFunkHecke_four_three_I_mul_pow_four` —
  `Ft_{4,3}[iz⁴, P₁, 1] = −(π/2) ((r² − 6ρ²)/ρ − (x y/(8ρ³))(r² + 8ρ²)) P₁(x)`;
* `fueterFunkHecke_three_three_inv_one_add_sq` — `Ft_{3,3}[1/(1 + z²), 1, 1] =
  2 [4/((r² + (ρ + 1)²)(r² + (ρ − 1)²)) − ων (2(r² − ρ² + 1)/(rρ (r² + (ρ + 1)²)(r² + (ρ − 1)²))
  + (arctan(r/(ρ + 1)) + arctan(r/(ρ − 1)))/(r²ρ²))]` on both components `ρ < 1`, `ρ > 1`;
* `fueterFunkHecke_three_three_pow_four` — `Ft_{3,3}[z⁴, 1, 1] = 16 (x² + (2/3) x y − y²)`;
* `fueterFunkHecke_three_three_pow_seven` —
  `Ft_{3,3}[z⁷, P₁, 1] = −8 (3x⁴ + 4x³y − 14x²y² − (28/5) x y³ + 7y⁴) P₁(x)`.

The printed right-hand sides are off by the constant factors `−4`, `−π/2`, `2`, `16` and `−8`
respectively; the values here were rechecked symbolically from (7), (8). The formulas as printed
fail (`…_printed`): at `x = 0`, `y = e₀` (`y = 2e₀` for the third example), resp. at `x = y = e₀`
with `P₁(x) = x₀ + x₁ e₁e₀`, the printed right-hand side is nonzero. The proofs compute
`𝒜 = −2ρ⁻¹ Im h'`, `ℬ = 2(Re h'/ρ − Im h/ρ²)` from Cauchy–Riemann, the integrals (7), (8) as
polynomial integrals (`p = 3`), moments of `√(1 − t²)` by the Sturm–Liouville identity (`p = 4`),
and by explicit antiderivatives with `arctan` (third example).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory Polynomial
open scoped ContDiff Real

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The coefficients for `q = 3`, `ℓ = 0` -/

/-- `𝒜 = 2 ρ⁻¹ ∂_ρ u = −2 ρ⁻¹ Im h'`. -/
private def exA (h : ℂ → ℂ) (s : Fin 2 → ℝ) : ℝ := -2 * ((s 1)⁻¹ * (deriv h (planeToC s)).im)

/-- `ℬ = 2 ∂_ρ (v/ρ) = 2 (Re h'/ρ − v/ρ²)`. -/
private def exB (h : ℂ → ℂ) (s : Fin 2 → ℝ) : ℝ :=
  2 * ((deriv h (planeToC s)).re / s 1 - (h (planeToC s)).im / s 1 ^ 2)

private theorem coordDeriv_one_eq {f : (Fin 2 → ℝ) → ℝ} {s : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f s) {f' : ℝ} (h : HasDerivAt (fun y => f ![s 0, y]) f' (s 1)) :
    coordDeriv 1 f s = f' := by
  have hl : HasDerivAt (fun y : ℝ => (![s 0, y] : Fin 2 → ℝ)) (Pi.single 1 1) (s 1) := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_const (s 1) (s 0)
    · simpa using hasDerivAt_id' (s 1)
  have hs : (![s 0, s 1] : Fin 2 → ℝ) = s := by
    funext i; fin_cases i <;> rfl
  have hf' : HasFDerivAt f (fderiv ℝ f s) (![s 0, s 1]) := by rw [hs]; exact hf.hasFDerivAt
  rw [coordDeriv]
  exact (hf'.comp_hasDerivAt (s 1) hl).unique h

private theorem hasDerivAt_line {h : ℂ → ℂ} {a y : ℝ} {h' : ℂ}
    (hd : HasDerivAt h h' ((a : ℂ) + (y : ℂ) * I)) :
    HasDerivAt (fun t : ℝ => h ((a : ℂ) + (t : ℂ) * I)) (h' * I) y := by
  have hl : HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * I) I y := by
    simpa using ((hasDerivAt_id (y : ℝ)).ofReal_comp.mul_const I).const_add (a : ℂ)
  exact hd.comp y hl

private theorem planeToC_cons (a b : ℝ) : planeToC ![a, b] = (a : ℂ) + (b : ℂ) * I := rfl

variable {Ξc : Set ℂ} {h : ℂ → ℂ}

private theorem coordDeriv_one_holPlaneRe (hΞ : IsOpen Ξc) (hh : DifferentiableOn ℂ h Ξc)
    {s : Fin 2 → ℝ} (hs : planeToC s ∈ Ξc) :
    coordDeriv 1 (holPlaneRe h) s = -(deriv h (planeToC s)).im := by
  have hd := (hh.differentiableAt (hΞ.mem_nhds hs)).hasDerivAt
  refine coordDeriv_one_eq (((contDiffOn_holPlaneRe hΞ hh).differentiableOn (by simp)
    ).differentiableAt ((isOpen_preimage_planeToC hΞ).mem_nhds hs)) ?_
  have := reCLM.hasFDerivAt.comp_hasDerivAt (s 1) (hasDerivAt_line (a := s 0) (y := s 1) hd)
  simpa [holPlaneRe, planeToC_cons, Function.comp_def] using this

private theorem coordDeriv_one_holPlaneIm_div (hΞ : IsOpen Ξc) (hh : DifferentiableOn ℂ h Ξc)
    {s : Fin 2 → ℝ} (hs : planeToC s ∈ Ξc) (hs1 : s 1 ≠ 0) :
    coordDeriv 1 (fun t => holPlaneIm h t / t 1) s =
      ((deriv h (planeToC s)).re * s 1 - (h (planeToC s)).im) / s 1 ^ 2 := by
  have hd := (hh.differentiableAt (hΞ.mem_nhds hs)).hasDerivAt
  have hΞ' := isOpen_preimage_planeToC hΞ
  have hv : DifferentiableAt ℝ (holPlaneIm h) s :=
    ((contDiffOn_holPlaneIm hΞ hh).differentiableOn (by simp)).differentiableAt (hΞ'.mem_nhds hs)
  have hdiff : DifferentiableAt ℝ (fun t : Fin 2 → ℝ => holPlaneIm h t / t 1) s := by
    fun_prop (disch := exact hs1)
  refine coordDeriv_one_eq hdiff ?_
  have h1 := imCLM.hasFDerivAt.comp_hasDerivAt (s 1) (hasDerivAt_line (a := s 0) (y := s 1) hd)
  have h2 := h1.div (hasDerivAt_id' (s 1)) hs1
  simp only [Function.comp_def, imCLM_apply, mul_im, I_re, mul_zero, I_im, mul_one,
    add_zero] at h2
  exact h2

/-- The two pointwise identities: on `Ξ`, `2 ρ⁻¹∂_ρ u = 𝒜` and `2 ∂_ρ(v/ρ) = ℬ`. -/
private theorem lemmaTwo_eq (hΞ : IsOpen Ξc) (hh : DifferentiableOn ℂ h Ξc)
    {s : Fin 2 → ℝ} (hs : planeToC s ∈ Ξc) (hs1 : s 1 ≠ 0) :
    lemmaTwoCoeff (2 * ((0 + 1 : ℕ) : ℝ)) (0 + 1) * (invCoordDeriv 1)^[0 + 1] (holPlaneRe h) s =
        exA h s ∧
      lemmaTwoCoeff (2 * ((0 + 1 : ℕ) : ℝ)) (0 + 1) *
        (derivInvCoord 1)^[0 + 1] (holPlaneIm h) s = exB h s := by
  have hc : lemmaTwoCoeff (2 * ((0 + 1 : ℕ) : ℝ)) (0 + 1) = 2 := by
    simp [lemmaTwoCoeff]
  refine ⟨?_, ?_⟩
  · rw [hc, Function.iterate_one, invCoordDeriv, coordDeriv_one_holPlaneRe hΞ hh hs, exA]
    ring
  · rw [hc, Function.iterate_one, derivInvCoord, coordDeriv_one_holPlaneIm_div hΞ hh hs hs1, exB]
    field_simp

private theorem funkHeckeA_congr {p k : ℕ} {u u' : (Fin 2 → ℝ) → ℝ} {r ρ : ℝ}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, u ![r * t, ρ] = u' ![r * t, ρ]) :
    funkHeckeA p k u r ρ = funkHeckeA p k u' r ρ := by
  unfold funkHeckeA
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [h t ht]

private theorem funkHeckeB_congr {p k : ℕ} {v v' : (Fin 2 → ℝ) → ℝ} {r ρ : ℝ}
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, v ![r * t, ρ] = v' ![r * t, ρ]) :
    funkHeckeB p k v r ρ = funkHeckeB p k v' r ρ := by
  unfold funkHeckeB
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [h t ht]

/-- **The closed form for `q = 3`, `ℓ = 0`**: on `Ω`, `Ft[h, Pₖ, Pℓ] = (A[𝒜] − ων B[ℬ]) Pₖ Pℓ` with
`𝒜 = −2 ρ⁻¹ Im h'(θ + iρ)`, `ℬ = 2 (Re h'(θ + iρ)/ρ − Im h(θ + iρ)/ρ²)`. -/
private theorem fueterFunkHecke_three_eq {p k : ℕ} (hp : 3 ≤ p) (hΞ : IsOpen Ξc)
    (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξc)
    (hh : DifferentiableOn ℂ h Ξc) {Pk : CliffordPolynomial p}
    (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize p Pk x) =
      cliffordPolynomialRealize p Pk x)
    {Pl : CliffordPolynomial 3} (hPl : Pl ∈ homogeneousMonogenicSubmodule 3 0)
    {X : EuclideanPoint (p + 3)} (hX : X ∈ biaxialDomain p 3 (planeToC ⁻¹' Ξc)) :
    fueterFunkHecke p 3 0 k h Pk Pl X =
      biaxialMul 3 (funkHeckeA p k (exA h)) (fun r ρ => -funkHeckeB p k (exB h) r ρ)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize 3 Pl) X := by
  rw [fueterFunkHecke_eqOn hp (M := 1) rfl hΞ hΞc hinv hh hPk hev hPl hX]
  set r := Real.sqrt (euclideanNormSq (firstBlockPart 3 X))
  set ρ := Real.sqrt (euclideanNormSq (secondBlockPart p X))
  have hX' : planeToC ![r, ρ] ∈ Ξc := hX
  have hρ : ρ ≠ 0 := by
    have := hΞc _ hX'
    simp [planeToC] at this
    exact this.ne'
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, planeToC ![r * t, ρ] ∈ Ξc := fun t ht => by
    have := hinv _ hX' t ht
    simpa [planeToC, mul_comm] using this
  have e1 : funkHeckeA p k (fun s => lemmaTwoCoeff (2 * ((0 + 1 : ℕ) : ℝ)) (0 + 1) *
      (invCoordDeriv 1)^[0 + 1] (holPlaneRe h) s) r ρ = funkHeckeA p k (exA h) r ρ :=
    funkHeckeA_congr fun t ht => (lemmaTwo_eq hΞ hh (hmem t ht) hρ).1
  have e2 : funkHeckeB p k (fun s => lemmaTwoCoeff (2 * ((0 + 1 : ℕ) : ℝ)) (0 + 1) *
      (derivInvCoord 1)^[0 + 1] (holPlaneIm h) s) r ρ = funkHeckeB p k (exB h) r ρ :=
    funkHeckeB_congr fun t ht => (lemmaTwo_eq hΞ hh (hmem t ht) hρ).2
  simp only [biaxialMul]
  rw [e1, e2]

/-! ## The integrals -/

private theorem integral_even_poly (c₀ c₂ c₄ c₆ c₈ : ℝ) :
    ∫ t in (-1 : ℝ)..1, (c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6 + c₈ * t ^ 8) =
      2 * c₀ + 2 / 3 * c₂ + 2 / 5 * c₄ + 2 / 7 * c₆ + 2 / 9 * c₈ := by
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c₀ * t + c₂ / 3 * t ^ 3 + c₄ / 5 * t ^ 5 +
      c₆ / 7 * t ^ 7 + c₈ / 9 * t ^ 9) (c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6 + c₈ * t ^ 8) t :=
    fun t => by
      have := (((((hasDerivAt_id' t).const_mul c₀).add ((hasDerivAt_pow 3 t).const_mul
        (c₂ / 3))).add ((hasDerivAt_pow 5 t).const_mul (c₄ / 5))).add
          ((hasDerivAt_pow 7 t).const_mul (c₆ / 7))).add ((hasDerivAt_pow 9 t).const_mul (c₈ / 9))
      convert this using 1
      push_cast
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((by fun_prop : Continuous fun t : ℝ =>
      c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6 + c₈ * t ^ 8).intervalIntegrable _ _)]
  ring

/-- The weight `√(1 − t²)` of `p = 4` integrates to `π/2`. -/
private theorem integral_weight_four :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (1 / 2 : ℝ) = π / 2 := by
  simp_rw [← Real.sqrt_eq_rpow]
  exact integral_sqrt_one_sub_sq

private theorem intervalIntegrable_weight_pow (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ n) volume (-1) 1 := by
  have := intervalIntegrable_gegenbauerIntegrand (μ := 1) (by norm_num) (X ^ n)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  simpa using this

/-- The Sturm–Liouville recurrence of the moments for `μ = 1`:
`(n + 4) m_{n+2} = (n + 1) m_n`. -/
private theorem moment_four_succ (n : ℕ) :
    ((n : ℝ) + 4) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ (n + 2) =
      ((n : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ n := by
  have h := gegenbauerIntegral_sturmLiouville (μ := 1) (by norm_num) (X ^ (n + 1))
  have hp : (1 - X ^ 2) * derivative (X ^ (n + 1) : ℝ[X]) - C (2 * 1 + 1) * X * X ^ (n + 1) =
      C ((n : ℝ) + 1) * X ^ n - C ((n : ℝ) + 4) * X ^ (n + 2) := by
    rw [derivative_X_pow, Nat.add_sub_cancel, show (2 : ℝ) * 1 + 1 = 3 by norm_num]
    simp only [map_add, map_natCast, map_one, map_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  rw [hp, gegenbauerIntegral_sub (by norm_num), gegenbauerIntegral_C_mul,
    gegenbauerIntegral_C_mul, sub_eq_zero] at h
  simp only [gegenbauerIntegral, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  simpa using h.symm

private theorem integral_even_poly_four (c₀ c₂ c₄ c₆ : ℝ) :
    ∫ t in (-1 : ℝ)..1, (c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6) * (1 - t ^ 2) ^ (1 / 2 : ℝ) =
      π / 2 * c₀ + π / 8 * c₂ + π / 16 * c₄ + 5 * π / 128 * c₆ := by
  have m0 : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ 0 = π / 2 := by
    simpa using integral_weight_four
  have m2 := moment_four_succ 0
  have m4 := moment_four_succ 2
  have m6 := moment_four_succ 4
  simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add, Nat.reduceAdd] at m2 m4 m6
  have e : ∀ t : ℝ, (c₀ + c₂ * t ^ 2 + c₄ * t ^ 4 + c₆ * t ^ 6) * (1 - t ^ 2) ^ (1 / 2 : ℝ) =
      c₀ * ((1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ 0) + c₂ * ((1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ 2) +
        c₄ * ((1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ 4) + c₆ * ((1 - t ^ 2) ^ (1 / 2 : ℝ) * t ^ 6) :=
    fun t => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · linear_combination (c₀ + c₂ / 4 + c₄ / 8 + 5 * c₆ / 64) * m0 +
      (c₂ / 4 + c₄ / 8 + 5 * c₆ / 64) * m2 + (c₄ / 6 + 5 * c₆ / 48) * m4 + c₆ / 8 * m6
  all_goals (repeat' apply IntervalIntegrable.add) <;>
    exact (intervalIntegrable_weight_pow _).const_mul _

/-! ## The Clifford algebra of `x`, `y` -/

section Algebra

variable {p q : ℕ}

private theorem cliffordPolynomialRealize_one' {n : ℕ} (x : EuclideanPoint n) :
    cliffordPolynomialRealize n 1 x = 1 :=
  cliffordPolynomialRealize_ofClifford_one x

end Algebra

/-! ## Example 1 -/

private theorem deriv_I_mul (w : ℂ) : deriv (fun z => I * z) w = I := by
  simp

private theorem ex1_A (r ρ : ℝ) : funkHeckeA 3 0 (exA fun z => I * z) r ρ = -4 / ρ := by
  unfold funkHeckeA exA
  simp [deriv_I_mul]
  ring

private theorem ex1_B (r ρ : ℝ) :
    funkHeckeB 3 0 (exB fun z => I * z) r ρ = -4 * r / (3 * ρ ^ 2) := by
  unfold funkHeckeB exB
  simp [deriv_I_mul, planeToC_cons]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => (0 : ℝ) + 2 * r / ρ ^ 2 * t ^ 2 +
    0 * t ^ 4 + 0 * t ^ 6 + 0 * t ^ 8) fun t _ => by simp only; ring, integral_even_poly]
  ring

private theorem isOpen_upper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

private theorem upper_inv :
    ∀ z ∈ {z : ℂ | 0 < z.im}, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈
      {z : ℂ | 0 < z.im} := fun z hz a _ => by simpa using hz

/-- **[PS15, Remark 2], the first example**: `Ft_{3,3}[iz, 1, 1] = −4 (1/ρ − x y/(3ρ³))` on
`Ω = {ρ > 0}`. The printed right-hand side `1/ρ − x y/(3ρ³)` is off by the factor `−4`. -/
theorem fueterFunkHecke_three_three_I_mul :
    EqOn (fueterFunkHecke 3 3 0 0 (fun z => I * z) 1 1)
      (fun X => (-4 : ℝ) • ((Real.sqrt (euclideanNormSq (secondBlockPart 3 X)))⁻¹ • 1 -
        (3 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3)⁻¹ •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro X hX
  rw [fueterFunkHecke_three_eq (by norm_num) isOpen_upper (fun z hz => hz) upper_inv
    (by fun_prop) one_mem_homogeneousMonogenicSubmodule
    (fun x => by rw [cliffordPolynomialRealize_one', map_one])
    one_mem_homogeneousMonogenicSubmodule hX]
  simp only [biaxialMul, cliffordPolynomialRealize_one', map_one, mul_one]
  rw [ex1_A, ex1_B, show -(-4 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
    (3 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2)) =
      Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) *
        (4 / (3 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2)) by ring,
    smul_firstBlockUnit_mul]
  module

/-! ## Example 4 -/

private theorem deriv_pow' (n : ℕ) (w : ℂ) : deriv (fun z => z ^ n) w = n * w ^ (n - 1) := by
  simp

private theorem ex4_A (r ρ : ℝ) (hρ : ρ ≠ 0) :
    funkHeckeA 3 0 (exA fun z => z ^ 4) r ρ = -16 * (r ^ 2 - ρ ^ 2) := by
  unfold funkHeckeA
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 8 * ρ ^ 2 + -24 * r ^ 2 * t ^ 2 +
    0 * t ^ 4 + 0 * t ^ 6 + 0 * t ^ 8) fun t _ => by
      simp only [exA, deriv_pow']; simp [planeToC_cons, pow_succ]; field_simp; ring,
    integral_even_poly]
  simp
  ring

private theorem ex4_B (r ρ : ℝ) (hρ : ρ ≠ 0) :
    funkHeckeB 3 0 (exB fun z => z ^ 4) r ρ = -32 * r * ρ / 3 := by
  unfold funkHeckeB
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 0 + -16 * r * ρ * t ^ 2 +
    0 * t ^ 4 + 0 * t ^ 6 + 0 * t ^ 8) fun t _ => by
      simp only [exB, deriv_pow']; simp [planeToC_cons, pow_succ]; field_simp; ring,
    integral_even_poly]
  simp
  ring

/-- **[PS15, p. 11], the first example**: `Ft_{3,3}[z⁴, 1, 1] = 16 (x² + (2/3) x y − y²)` on
`Ω = {ρ > 0}`. The printed right-hand side `x² + (2/3) x y − y²` is off by the factor `16`. -/
theorem fueterFunkHecke_three_three_pow_four :
    EqOn (fueterFunkHecke 3 3 0 0 (fun z => z ^ 4) 1 1)
      (fun X => (16 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 +
        (2 / 3 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
        secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro X hX
  have hρ : Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ≠ 0 := by
    have : 0 < Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) := by
      simpa [biaxialDomain, planeToC] using hX
    exact this.ne'
  rw [fueterFunkHecke_three_eq (by norm_num) isOpen_upper (fun z hz => hz) upper_inv
    (by fun_prop) one_mem_homogeneousMonogenicSubmodule
    (fun x => by rw [cliffordPolynomialRealize_one', map_one])
    one_mem_homogeneousMonogenicSubmodule hX]
  simp only [biaxialMul, cliffordPolynomialRealize_one', map_one, mul_one]
  rw [firstBlockHom_sq, secondBlockHom_sq, ex4_A _ _ hρ, ex4_B _ _ hρ,
    show -(-32 * Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) *
    Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) / 3) =
      Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) *
        (32 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) / 3) by ring,
    smul_firstBlockUnit_mul, show 32 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) / 3 *
      (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)))⁻¹ = 32 / 3 by field_simp]
  module

/-! ## Example 5 -/

private theorem ex5_A (r ρ : ℝ) (hr : r ≠ 0) (hρ : ρ ≠ 0) :
    funkHeckeA 3 1 (exA fun z => z ^ 7) r ρ =
      -8 * (3 * r ^ 4 - 14 * r ^ 2 * ρ ^ 2 + 7 * ρ ^ 4) := by
  unfold funkHeckeA
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 0 + -84 * r * ρ ^ 4 * t ^ 2 +
    280 * r ^ 3 * ρ ^ 2 * t ^ 4 + -84 * r ^ 5 * t ^ 6 + 0 * t ^ 8) fun t _ => by
      simp only [exA, deriv_pow']; simp [planeToC_cons, pow_succ]; field_simp; ring,
    integral_even_poly]
  simp
  field_simp
  ring

private theorem ex5_B (r ρ : ℝ) (hr : r ≠ 0) (hρ : ρ ≠ 0) :
    funkHeckeB 3 1 (exB fun z => z ^ 7) r ρ = -32 * r * ρ * (5 * r ^ 2 - 7 * ρ ^ 2) / 5 := by
  unfold funkHeckeB
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 6 * ρ ^ 5 +
    -6 * ρ ^ 3 * (14 * r ^ 2 + 3 * ρ ^ 2) * t ^ 2 +
      14 * r ^ 2 * ρ * (5 * r ^ 2 + 18 * ρ ^ 2) * t ^ 4 +
      -210 * r ^ 4 * ρ * t ^ 6 + 0 * t ^ 8) fun t _ => by
      simp only [exB, deriv_pow']
      simp [planeToC_cons, pow_succ, gegenbauerPolynomial_add_two]
      field_simp
      ring,
    integral_even_poly]
  simp [gegenbauerPolynomial_add_two]
  field_simp
  ring

/-- **[PS15, p. 11], the second example**: for `P₁` homogeneous monogenic of degree `1` with even
values, `Ft_{3,3}[z⁷, P₁, 1] = −8 (3x⁴ + 4x³y − 14x²y² − (28/5) x y³ + 7y⁴) P₁(x)` on
`Ω = {ρ > 0}`. The printed right-hand side is off by the factor `−8`. -/
theorem fueterFunkHecke_three_three_pow_seven {P : CliffordPolynomial 3}
    (hP : P ∈ homogeneousMonogenicSubmodule 3 1)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize 3 P x) =
      cliffordPolynomialRealize 3 P x) :
    EqOn (fueterFunkHecke 3 3 0 1 (fun z => z ^ 7) P 1)
      (fun X => (-8 : ℝ) •
        ((3 : ℝ) • firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 4 +
          (4 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 3 *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
          (14 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2) -
          (28 / 5 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 3) +
          (7 : ℝ) • secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 4) *
        firstBlockHom 3 3 (cliffordPolynomialRealize 3 P (firstBlockPart 3 X)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro X hX
  have hρ : Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ≠ 0 := by
    have : 0 < Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) := by
      simpa [biaxialDomain, planeToC] using hX
    exact this.ne'
  rw [fueterFunkHecke_three_eq (by norm_num) isOpen_upper (fun z hz => hz) upper_inv
    (by fun_prop) hP hev one_mem_homogeneousMonogenicSubmodule hX]
  simp only [biaxialMul, cliffordPolynomialRealize_one', map_one, mul_one]
  rcases eq_or_ne (Real.sqrt (euclideanNormSq (firstBlockPart 3 X))) 0 with hr | hr
  · rw [firstBlockHom_realize_eq_zero (k := 0) hP hr, mul_zero, mul_zero]
  have hx := firstBlockHom_mul_self (p := 3) (q := 3) X
  have hy := secondBlockHom_mul_self (p := 3) (q := 3) X
  set x := firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X))
  set y := secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))
  set r := Real.sqrt (euclideanNormSq (firstBlockPart 3 X))
  set ρ := Real.sqrt (euclideanNormSq (secondBlockPart 3 X))
  have e1 : x ^ 4 = (r ^ 4) • 1 := by
    rw [show x ^ 4 = x * x * (x * x) by noncomm_ring, hx, smul_mul_smul_comm, one_mul]
    congr 1; ring
  have e2 : x ^ 3 * y = (-r ^ 2) • (x * y) := by
    rw [show x ^ 3 * y = x * x * (x * y) by noncomm_ring, hx, smul_mul_assoc, one_mul]
  have e3 : x ^ 2 * y ^ 2 = (r ^ 2 * ρ ^ 2) • 1 := by
    rw [show x ^ 2 * y ^ 2 = x * x * (y * y) by noncomm_ring, hx, hy, smul_mul_smul_comm,
      one_mul]
    congr 1; ring
  have e4 : x * y ^ 3 = (-ρ ^ 2) • (x * y) := by
    rw [show x * y ^ 3 = x * y * (y * y) by noncomm_ring, hy, mul_smul_comm, mul_one]
  have e5 : y ^ 4 = (ρ ^ 4) • 1 := by
    rw [show y ^ 4 = y * y * (y * y) by noncomm_ring, hy, smul_mul_smul_comm, one_mul]
    congr 1; ring
  rw [e1, e2, e3, e4, e5, ex5_A _ _ hr hρ, ex5_B _ _ hr hρ,
    show -(-32 * r * ρ * (5 * r ^ 2 - 7 * ρ ^ 2) / 5) = r * (32 * ρ * (5 * r ^ 2 - 7 * ρ ^ 2) / 5)
      by ring, smul_firstBlockUnit_mul,
    show 32 * ρ * (5 * r ^ 2 - 7 * ρ ^ 2) / 5 * ρ⁻¹ = 32 * (5 * r ^ 2 - 7 * ρ ^ 2) / 5 by
      field_simp]
  congr 1
  module

/-! ## Example 2 -/

private theorem deriv_I_mul_pow (n : ℕ) (w : ℂ) :
    deriv (fun z => I * z ^ n) w = I * (n * w ^ (n - 1)) := by
  simp

private theorem ex2_A (r ρ : ℝ) (hr : r ≠ 0) (hρ : ρ ≠ 0) :
    funkHeckeA 4 1 (exA fun z => I * z ^ 4) r ρ = -π * (r ^ 2 - 6 * ρ ^ 2) / (2 * ρ) := by
  unfold funkHeckeA
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => (0 + 48 * r * ρ * t ^ 2 +
    -16 * r ^ 3 / ρ * t ^ 4 + 0 * t ^ 6) * (1 - t ^ 2) ^ (1 / 2 : ℝ)) fun t _ => by
      simp only [exA, deriv_I_mul_pow]; norm_num [planeToC_cons, pow_succ]; field_simp; ring,
    integral_even_poly_four]
  norm_num
  field_simp
  ring

private theorem ex2_B (r ρ : ℝ) (hr : r ≠ 0) (hρ : ρ ≠ 0) :
    funkHeckeB 4 1 (exB fun z => I * z ^ 4) r ρ = -π * r * (r ^ 2 + 8 * ρ ^ 2) / (16 * ρ ^ 2) := by
  unfold funkHeckeB
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => (-6 * ρ ^ 2 +
    12 * (r ^ 2 + 2 * ρ ^ 2) * t ^ 2 + 2 * r ^ 2 * (r ^ 2 - 24 * ρ ^ 2) / ρ ^ 2 * t ^ 4 +
      -8 * r ^ 4 / ρ ^ 2 * t ^ 6) * (1 - t ^ 2) ^ (1 / 2 : ℝ)) fun t _ => by
      simp only [exB, deriv_I_mul_pow]
      norm_num [planeToC_cons, pow_succ, gegenbauerPolynomial_add_two]
      left
      field_simp
      ring,
    integral_even_poly_four]
  norm_num [gegenbauerPolynomial_add_two]
  field_simp
  ring

/-- **[PS15, Remark 2], the second example**: for `P₁` homogeneous monogenic of degree `1` in `ℝ⁴`
with even values, `Ft_{4,3}[iz⁴, P₁, 1] = −(π/2) ((r² − 6ρ²)/ρ − (x y/(8ρ³))(r² + 8ρ²)) P₁(x)` on
`Ω = {ρ > 0}`. The printed right-hand side is off by the factor `−π/2`. -/
theorem fueterFunkHecke_four_three_I_mul_pow_four {P : CliffordPolynomial 4}
    (hP : P ∈ homogeneousMonogenicSubmodule 4 1)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize 4 P x) =
      cliffordPolynomialRealize 4 P x) :
    EqOn (fueterFunkHecke 4 3 0 1 (fun z => I * z ^ 4) P 1)
      (fun X => (-(π / 2)) •
        (((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            6 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
              Real.sqrt (euclideanNormSq (secondBlockPart 4 X))) • 1 -
          ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
            8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
              (8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 3)) •
            (firstBlockHom 4 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 4 3 (CliffordAlgebra.ι _ (secondBlockPart 4 X)))) *
        firstBlockHom 4 3 (cliffordPolynomialRealize 4 P (firstBlockPart 3 X)))
      (biaxialDomain 4 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro X hX
  have hρ : Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ≠ 0 := by
    have : 0 < Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) := by
      simpa [biaxialDomain, planeToC] using hX
    exact this.ne'
  rw [fueterFunkHecke_three_eq (by norm_num) isOpen_upper (fun z hz => hz) upper_inv
    (by fun_prop) hP hev one_mem_homogeneousMonogenicSubmodule hX]
  simp only [biaxialMul, cliffordPolynomialRealize_one', map_one, mul_one]
  rcases eq_or_ne (Real.sqrt (euclideanNormSq (firstBlockPart 3 X))) 0 with hr | hr
  · rw [firstBlockHom_realize_eq_zero (k := 0) hP hr, mul_zero, mul_zero]
  set r := Real.sqrt (euclideanNormSq (firstBlockPart 3 X))
  set ρ := Real.sqrt (euclideanNormSq (secondBlockPart 4 X))
  rw [ex2_A _ _ hr hρ, ex2_B _ _ hr hρ,
    show -(-π * r * (r ^ 2 + 8 * ρ ^ 2) / (16 * ρ ^ 2)) =
      r * (π * (r ^ 2 + 8 * ρ ^ 2) / (16 * ρ ^ 2)) by ring, smul_firstBlockUnit_mul]
  congr 1
  module

/-! ## Example 3 -/

private theorem one_add_sq_ne_zero {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≠ 1) : 1 + z ^ 2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [sq] at hre him
  have him' : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 him' with h0 | h0
  · rw [h0] at hre
    have : (z.im - 1) * (z.im + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hz1 (by linarith)
    · linarith
  · linarith

private theorem deriv_inv_one_add_sq {w : ℂ} (hw : 1 + w ^ 2 ≠ 0) :
    deriv (fun z : ℂ => 1 / (1 + z ^ 2)) w = -(2 * w) / (1 + w ^ 2) ^ 2 := by
  have h := ((hasDerivAt_pow 2 w).const_add 1).inv hw
  simp only [one_div]
  rw [show (fun z : ℂ => (1 + z ^ 2)⁻¹) = (fun x => 1 + x ^ 2)⁻¹ from rfl, h.deriv]
  push_cast
  ring

private theorem upperPlane_pos {θ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    0 < θ ^ 2 + (ρ + 1) ^ 2 ∧ 0 < θ ^ 2 + (ρ - 1) ^ 2 := by
  have : 0 < (ρ - 1) ^ 2 := by
    have : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ1
    positivity
  constructor <;> positivity

private theorem ex3_hpt {θ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    (-(2 * ((θ : ℂ) + ρ * I)) / (1 + ((θ : ℂ) + ρ * I) ^ 2) ^ 2) =
      ((2 * θ * (3 * ρ ^ 4 + 2 * ρ ^ 2 * θ ^ 2 - 2 * ρ ^ 2 - θ ^ 4 - 2 * θ ^ 2 - 1) /
        ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) ^ 2 : ℝ) : ℂ) +
      ((-2 * ρ * (ρ ^ 4 - 2 * ρ ^ 2 * θ ^ 2 - 2 * ρ ^ 2 - 3 * θ ^ 4 - 2 * θ ^ 2 + 1) /
        ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) ^ 2 : ℝ) : ℂ) * I := by
  obtain ⟨h1, h2⟩ := upperPlane_pos (θ := θ) hρ hρ1
  have hw : 1 + ((θ : ℂ) + ρ * I) ^ 2 ≠ 0 :=
    one_add_sq_ne_zero (by simpa using hρ) (by simpa using hρ1)
  set a : ℝ := 2 * θ * (3 * ρ ^ 4 + 2 * ρ ^ 2 * θ ^ 2 - 2 * ρ ^ 2 - θ ^ 4 - 2 * θ ^ 2 - 1) /
        ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) ^ 2 with ha
  set b : ℝ := -2 * ρ * (ρ ^ 4 - 2 * ρ ^ 2 * θ ^ 2 - 2 * ρ ^ 2 - 3 * θ ^ 4 - 2 * θ ^ 2 + 1) /
        ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) ^ 2 with hb
  rw [div_eq_iff (pow_ne_zero 2 hw)]
  apply Complex.ext <;> simp [pow_succ] <;> rw [ha, hb] <;> field_simp <;> ring

private theorem ex3_h {θ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    1 / (1 + ((θ : ℂ) + ρ * I) ^ 2) =
      (((1 + θ ^ 2 - ρ ^ 2) / ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) : ℝ) : ℂ) +
      ((-2 * θ * ρ / ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) : ℝ) : ℂ) * I := by
  obtain ⟨h1, h2⟩ := upperPlane_pos (θ := θ) hρ hρ1
  have hw : 1 + ((θ : ℂ) + ρ * I) ^ 2 ≠ 0 :=
    one_add_sq_ne_zero (by simpa using hρ) (by simpa using hρ1)
  set a : ℝ := (1 + θ ^ 2 - ρ ^ 2) / ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) with ha
  set b : ℝ := -2 * θ * ρ / ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) with hb
  rw [div_eq_iff hw]
  apply Complex.ext <;> simp [pow_succ] <;> rw [ha, hb] <;> field_simp <;> ring

private theorem ex3_exA {θ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    exA (fun z => 1 / (1 + z ^ 2)) ![θ, ρ] =
      4 * (ρ ^ 4 - 2 * ρ ^ 2 * θ ^ 2 - 2 * ρ ^ 2 - 3 * θ ^ 4 - 2 * θ ^ 2 + 1) /
        ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) ^ 2 := by
  obtain ⟨h1, h2⟩ := upperPlane_pos (θ := θ) hρ hρ1
  have hw : 1 + ((θ : ℂ) + ρ * I) ^ 2 ≠ 0 :=
    one_add_sq_ne_zero (by simpa using hρ) (by simpa using hρ1)
  rw [exA, planeToC_cons, deriv_inv_one_add_sq hw, ex3_hpt hρ hρ1]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
    zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

private theorem ex3_exB {θ ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    exB (fun z => 1 / (1 + z ^ 2)) ![θ, ρ] =
      16 * ρ * θ * (ρ ^ 2 + θ ^ 2 - 1) / ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) ^ 2 := by
  obtain ⟨h1, h2⟩ := upperPlane_pos (θ := θ) hρ hρ1
  have hw : 1 + ((θ : ℂ) + ρ * I) ^ 2 ≠ 0 :=
    one_add_sq_ne_zero (by simpa using hρ) (by simpa using hρ1)
  rw [exB, planeToC_cons, deriv_inv_one_add_sq hw, ex3_hpt hρ hρ1, ex3_h hρ hρ1]
  simp only [add_im, add_re, ofReal_im, mul_im, mul_re, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

/-- `D(θ) = (θ² + (ρ + 1)²)(θ² + (ρ − 1)²) = |1 + (θ + iρ)²|²`, along `θ = rt`. -/
private theorem hasDerivAt_ex3_den (r ρ t : ℝ) :
    HasDerivAt (fun t : ℝ => ((r * t) ^ 2 + (ρ + 1) ^ 2) * ((r * t) ^ 2 + (ρ - 1) ^ 2))
      ((2 * r * (r * t)) * ((r * t) ^ 2 + (ρ - 1) ^ 2) +
        ((r * t) ^ 2 + (ρ + 1) ^ 2) * (2 * r * (r * t))) t := by
  have hθ : HasDerivAt (fun t : ℝ => (r * t) ^ 2) (2 * r * (r * t)) t := by
    convert ((hasDerivAt_id' t).const_mul r).pow 2 using 1
    push_cast; ring
  exact (hθ.add_const _).mul (hθ.add_const _)

private theorem ex3_A (r ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    funkHeckeA 3 0 (exA fun z => 1 / (1 + z ^ 2)) r ρ =
      8 / ((r ^ 2 + (ρ + 1) ^ 2) * (r ^ 2 + (ρ - 1) ^ 2)) := by
  have hpos := fun θ : ℝ => upperPlane_pos (θ := θ) hρ hρ1
  set E : ℝ → ℝ := fun θ =>
    4 * (ρ ^ 4 - 2 * ρ ^ 2 * θ ^ 2 - 2 * ρ ^ 2 - 3 * θ ^ 4 - 2 * θ ^ 2 + 1) /
    ((θ ^ 2 + (ρ + 1) ^ 2) * (θ ^ 2 + (ρ - 1) ^ 2)) ^ 2 with hE
  have hcont : Continuous fun t : ℝ => E (r * t) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    have := hpos (r * t)
    positivity
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ =>
      4 * t / (((r * t) ^ 2 + (ρ + 1) ^ 2) * ((r * t) ^ 2 + (ρ - 1) ^ 2))) (E (r * t)) t := by
    intro t
    have := hpos (r * t)
    have hd := ((hasDerivAt_id' t).const_mul 4).div (hasDerivAt_ex3_den r ρ t) (by positivity)
    convert hd using 1
    rw [hE]
    field_simp
    ring
  unfold funkHeckeA
  rw [intervalIntegral.integral_congr (g := fun t => E (r * t)) fun t _ => by
      rw [radialPlanePoint, ex3_exA hρ hρ1]; simp [hE],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hcont.intervalIntegrable _ _)]
  have := hpos r
  simp
  field_simp
  ring

private theorem ex3_B (r ρ : ℝ) (hr : r ≠ 0) (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    funkHeckeB 3 0 (exB fun z => 1 / (1 + z ^ 2)) r ρ =
      2 * (2 * (r ^ 2 - ρ ^ 2 + 1) / (r * ρ * ((r ^ 2 + (ρ + 1) ^ 2) * (r ^ 2 + (ρ - 1) ^ 2))) +
        (Real.arctan (r / (ρ + 1)) + Real.arctan (r / (ρ - 1))) / (r ^ 2 * ρ ^ 2)) := by
  have hpos := fun θ : ℝ => upperPlane_pos (θ := θ) hρ hρ1
  have ha : ρ + 1 ≠ 0 := by linarith
  have hb : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ1
  set E : ℝ → ℝ := fun t => 16 * ρ * (r * t) * (ρ ^ 2 + (r * t) ^ 2 - 1) /
    (((r * t) ^ 2 + (ρ + 1) ^ 2) * ((r * t) ^ 2 + (ρ - 1) ^ 2)) ^ 2 * t with hE
  have hcont : Continuous E := by
    refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_) (by fun_prop)
    have := hpos (r * t)
    positivity
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ =>
      (2 * (r * t) * ((r * t) ^ 2 - ρ ^ 2 + 1) /
          (ρ * (((r * t) ^ 2 + (ρ + 1) ^ 2) * ((r * t) ^ 2 + (ρ - 1) ^ 2))) +
        (Real.arctan (r * t / (ρ + 1)) + Real.arctan (r * t / (ρ - 1))) / ρ ^ 2) / r ^ 2)
      (E t) t := by
    intro t
    have := hpos (r * t)
    have hθ : HasDerivAt (fun t : ℝ => r * t) r t := by
      simpa using (hasDerivAt_id' t).const_mul r
    have hnum : HasDerivAt (fun t : ℝ => 2 * (r * t) * ((r * t) ^ 2 - ρ ^ 2 + 1))
        (2 * r * ((r * t) ^ 2 - ρ ^ 2 + 1) + 2 * (r * t) * (2 * r * (r * t))) t := by
      have h2 : HasDerivAt (fun t : ℝ => (r * t) ^ 2) (2 * r * (r * t)) t := by
        convert hθ.pow 2 using 1
        push_cast; ring
      convert (hθ.const_mul 2).mul ((h2.sub_const (ρ ^ 2)).add_const 1) using 1
    have hrat := hnum.div ((hasDerivAt_ex3_den r ρ t).const_mul ρ) (by positivity)
    have hat1 := (Real.hasDerivAt_arctan (r * t / (ρ + 1))).comp t (hθ.div_const (ρ + 1))
    have hat2 := (Real.hasDerivAt_arctan (r * t / (ρ - 1))).comp t (hθ.div_const (ρ - 1))
    have hd := ((hrat.add ((hat1.add hat2).div_const (ρ ^ 2))).div_const (r ^ 2))
    refine hd.congr_deriv ?_
    rw [hE]
    field_simp
    ring
  unfold funkHeckeB
  rw [intervalIntegral.integral_congr (g := E) fun t _ => by
      rw [radialPlanePoint, ex3_exB hρ hρ1]; simp only [hE]; norm_num,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hcont.intervalIntegrable _ _)]
  have := hpos r
  simp [neg_div, Real.arctan_neg]
  field_simp
  ring

private theorem isOpen_upper_ne_one : IsOpen {z : ℂ | 0 < z.im ∧ z.im ≠ 1} :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_ne_fun continuous_im continuous_const)

/-- **[PS15, Remark 2], the third example**: on `Ω = {ρ > 0, ρ ≠ 1}`, with `r = |x|`, `ρ = |y|`,
`Ft_{3,3}[1/(1 + z²), 1, 1] = 2 [4/((r² + (ρ + 1)²)(r² + (ρ − 1)²)) − ων (2(r² − ρ² + 1)/(rρ (r² +
(ρ + 1)²)(r² + (ρ − 1)²)) + (arctan(r/(ρ + 1)) + arctan(r/(ρ − 1)))/(r²ρ²))]`, the same formula
on both components `ρ < 1` and `ρ > 1` of `Ω`; on the axis `x = 0` the term in `ων` vanishes
(`ω = 0`). The printed right-hand side is off by the factor `2`. -/
theorem fueterFunkHecke_three_three_inv_one_add_sq :
    EqOn (fueterFunkHecke 3 3 0 0 (fun z => 1 / (1 + z ^ 2)) 1 1)
      (fun X => (2 : ℝ) •
        ((4 / ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) • 1 -
          (2 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 1) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) *
              ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
                (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) +
            (Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1)) +
              Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1))) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2)) •
            (firstBlockUnit 3 X * secondBlockUnit 3 X)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im ∧ z.im ≠ 1})) := by
  intro X hX
  have hX' : 0 < Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ∧
      Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ≠ 1 := by
    simpa [biaxialDomain, planeToC] using hX
  rw [fueterFunkHecke_three_eq (by norm_num) isOpen_upper_ne_one (fun z hz => hz.1)
    (fun z hz a _ => by simpa using hz)
    (fun z hz => by
      have := one_add_sq_ne_zero hz.1 hz.2
      exact (by fun_prop (disch := exact this) :
        DifferentiableAt ℂ (fun z : ℂ => 1 / (1 + z ^ 2)) z).differentiableWithinAt)
    one_mem_homogeneousMonogenicSubmodule
    (fun x => by rw [cliffordPolynomialRealize_one', map_one])
    one_mem_homogeneousMonogenicSubmodule hX]
  simp only [biaxialMul, cliffordPolynomialRealize_one', map_one, mul_one]
  rw [ex3_A _ _ hX'.1 hX'.2]
  rcases eq_or_ne (Real.sqrt (euclideanNormSq (firstBlockPart 3 X))) 0 with hr | hr
  · have hω : firstBlockUnit 3 X = 0 := by
      rw [firstBlockUnit, hr, inv_zero, zero_smul]
    rw [hω, zero_mul, smul_zero, smul_zero, sub_zero, add_zero, smul_smul]
    congr 1
    ring
  rw [ex3_B _ _ hr hX'.1 hX'.2]
  module

/-! ## The printed formulas fail -/

section Printed

/-- The test polynomial `P₀(x) = x₀ + x₁ e₁e₀`, homogeneous monogenic of degree `1`, even. -/
private def testPoly (n : ℕ) : CliffordPolynomial (n + 2) :=
  CliffordPolynomial.tmul 1 (MvPolynomial.X 0) +
    CliffordPolynomial.tmul (CliffordAlgebra.ι _ (standardBasisVector 1) *
      CliffordAlgebra.ι _ (standardBasisVector 0)) (MvPolynomial.X 1)

private theorem testPoly_mem (n : ℕ) : testPoly n ∈ homogeneousMonogenicSubmodule (n + 2) 1 := by
  refine (mem_homogeneousMonogenicSubmodule _).2 ⟨add_mem
    (CliffordPolynomial.tmul_mem_homogeneous _ (MvPolynomial.isHomogeneous_X ℝ 0))
    (CliffordPolynomial.tmul_mem_homogeneous _ (MvPolynomial.isHomogeneous_X ℝ 1)), ?_⟩
  have h1 : euclideanNormSq (standardBasisVector (1 : Fin (n + 2))) = 1 := by
    simp [euclideanNormSq, standardBasisVector, Pi.single_apply]
  rw [PolynomialMonogenic, testPoly, polynomialDirac_add, polynomialDirac_tmul_X,
    polynomialDirac_tmul_X, ← mul_assoc, ι_mul_ι_self, h1, CliffordPolynomial.ofClifford,
    CliffordPolynomial.ofClifford]
  simp [← TensorProduct.add_tmul]

private theorem testPoly_apply (n : ℕ) (x : EuclideanPoint (n + 2)) :
    cliffordPolynomialRealize (n + 2) (testPoly n) x = x 0 • 1 + x 1 •
      (CliffordAlgebra.ι _ (standardBasisVector 1) *
        CliffordAlgebra.ι _ (standardBasisVector 0)) := by
  simp [testPoly]

private theorem testPoly_even (n : ℕ) (x : EuclideanPoint (n + 2)) :
    CliffordAlgebra.involute (cliffordPolynomialRealize (n + 2) (testPoly n) x) =
      cliffordPolynomialRealize (n + 2) (testPoly n) x := by
  simp [testPoly_apply]

private theorem euclideanNormSq_single {n : ℕ} (i : Fin n) (c : ℝ) :
    euclideanNormSq (Pi.single i c : EuclideanPoint n) = c ^ 2 := by
  simp [euclideanNormSq, Pi.single_apply]

/-- The point `x = 0`, `y = c e₀`. -/
private def yAxisPoint (c : ℝ) : EuclideanPoint (3 + 3) := fun i => if i.val = 3 then c else 0

private theorem firstBlockPart_yAxisPoint (c : ℝ) : firstBlockPart 3 (yAxisPoint c) = 0 := by
  funext i
  simp only [firstBlockPart, yAxisPoint, Fin.val_castAdd]
  have : ¬ (i.val = 3) := by omega
  simp [this]

private theorem secondBlockPart_yAxisPoint (c : ℝ) :
    secondBlockPart 3 (yAxisPoint c) = Pi.single 0 c := by
  funext j
  simp only [secondBlockPart, yAxisPoint, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd,
    Fin.val_zero]
  congr 1
  apply propext
  omega

private theorem yAxisPoint_mem {c : ℝ} (hc : 0 < c) {Ξc : Set ℂ}
    (h : ((0 : ℝ) : ℂ) + (c : ℂ) * I ∈ Ξc) :
    yAxisPoint c ∈ biaxialDomain 3 3 (planeToC ⁻¹' Ξc) := by
  show planeToC ![_, _] ∈ Ξc
  rw [firstBlockPart_yAxisPoint, secondBlockPart_yAxisPoint, euclideanNormSq_single,
    Real.sqrt_sq hc.le, show euclideanNormSq (0 : EuclideanPoint 3) = 0 by
      simp [euclideanNormSq], Real.sqrt_zero]
  exact h

/-- The point `x = e₀`, `y = e₀`. -/
private def diagPoint (n : ℕ) : EuclideanPoint (n + 2 + 3) :=
  fun i => if i.val = 0 ∨ i.val = n + 2 then 1 else 0

private theorem firstBlockPart_diagPoint (n : ℕ) :
    firstBlockPart 3 (diagPoint n) = Pi.single 0 1 := by
  funext i
  simp only [firstBlockPart, diagPoint, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd,
    Fin.val_zero]
  congr 1
  apply propext
  omega

private theorem secondBlockPart_diagPoint (n : ℕ) :
    secondBlockPart (n + 2) (diagPoint n) = Pi.single 0 1 := by
  funext j
  simp only [secondBlockPart, diagPoint, Pi.single_apply, Fin.ext_iff, Fin.val_natAdd,
    Fin.val_zero]
  congr 1
  apply propext
  omega

private theorem diagPoint_mem (n : ℕ) :
    diagPoint n ∈ biaxialDomain (n + 2) 3 (planeToC ⁻¹' {z | 0 < z.im}) := by
  show 0 < (planeToC ![_, _]).im
  rw [firstBlockPart_diagPoint, secondBlockPart_diagPoint]
  simp [planeToC, euclideanNormSq_single]

private theorem eq_zero_of_eq_smul {A : Type*} [AddCommGroup A] [Module ℝ A] {v : A} {c : ℝ}
    (hc : c ≠ 1) (h : v = c • v) : v = 0 := by
  have : (c - 1) • v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc)

private theorem smul_one_add_smul_ne_zero {A : Type*} [Ring A] [Algebra ℝ A] (h1 : (1 : A) ≠ 0)
    {w : A} (hw : w * w = (-1 : ℝ) • 1) {a b : ℝ} (ha : a ≠ 0) : a • 1 + b • w ≠ 0 := by
  intro h
  have e : (a • 1 + b • w) * (a • 1 - b • w) = (a ^ 2 + b ^ 2) • (1 : A) := by
    simp only [add_mul, mul_sub, smul_mul_smul_comm, one_mul, mul_one, hw]
    rw [mul_comm b a]
    module
  rw [h, zero_mul] at e
  have := (smul_eq_zero.1 e.symm).resolve_right h1
  have : 0 < a ^ 2 + b ^ 2 := by positivity
  linarith

/-- `y x = −x y`. -/
private theorem secondBlockHom_mul_firstBlockHom' {p q : ℕ} (X : EuclideanPoint (p + q)) :
    secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) *
        firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) =
      -(firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) *
        secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X))) := by
  rw [secondBlockHom_ι, firstBlockHom_ι, ι_firstBlock_mul_ι_secondBlock, neg_neg]

/-- `(x y)² = −r²ρ²`. -/
private theorem xy_mul_xy {p q : ℕ} (X : EuclideanPoint (p + q)) :
    firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) *
        secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) *
      (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) *
        secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X))) =
      (-(Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ 2 *
        Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ 2)) • 1 := by
  rw [mul_assoc, ← mul_assoc (secondBlockHom p q _), secondBlockHom_mul_firstBlockHom',
    neg_mul, mul_neg, mul_assoc, ← mul_assoc (firstBlockHom p q _), firstBlockHom_mul_self,
    secondBlockHom_mul_self, smul_mul_smul_comm, one_mul]
  rw [← neg_smul]
  congr 1
  ring

/-- **[PS15, Remark 2, p. 10], the first example as printed fails**: `Ft_{3,3}[iz, 1, 1] ≠
1/ρ − x y/(3ρ³)` on `Ω = {ρ > 0}`; the correct value is `−4` times this
(`fueterFunkHecke_three_three_I_mul`). -/
theorem fueterFunkHecke_three_three_I_mul_printed :
    ¬ EqOn (fueterFunkHecke 3 3 0 0 (fun z => I * z) 1 1)
      (fun X => (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)))⁻¹ • 1 -
        (3 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3)⁻¹ •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro h
  have hX := yAxisPoint_mem (c := 1) one_pos (Ξc := {z : ℂ | 0 < z.im}) (by simp)
  have h0 := eq_zero_of_eq_smul (by norm_num)
    ((fueterFunkHecke_three_three_I_mul hX).symm.trans (h hX)).symm
  simp [firstBlockPart_yAxisPoint, secondBlockPart_yAxisPoint, euclideanNormSq_single] at h0

/-- **[PS15, p. 11], the first example as printed fails**: `Ft_{3,3}[z⁴, 1, 1] ≠
x² + (2/3) x y − y²` on `Ω = {ρ > 0}`; the correct value is `16` times this
(`fueterFunkHecke_three_three_pow_four`). -/
theorem fueterFunkHecke_three_three_pow_four_printed :
    ¬ EqOn (fueterFunkHecke 3 3 0 0 (fun z => z ^ 4) 1 1)
      (fun X => firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 +
        (2 / 3 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
        secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2)
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro h
  have hX := yAxisPoint_mem (c := 1) one_pos (Ξc := {z : ℂ | 0 < z.im}) (by simp)
  have h0 := eq_zero_of_eq_smul (by norm_num)
    ((fueterFunkHecke_three_three_pow_four hX).symm.trans (h hX)).symm
  simp only [secondBlockHom_sq] at h0
  simp [firstBlockPart_yAxisPoint, secondBlockPart_yAxisPoint, euclideanNormSq_single] at h0

/-- **[PS15, Remark 2, p. 10], the third example as printed fails**:
`Ft_{3,3}[1/(1 + z²), 1, 1] ≠ 4/((r² + (ρ + 1)²)(r² + (ρ − 1)²)) − ων (2(r² − ρ² + 1)/(rρ (r² +
(ρ + 1)²)(r² + (ρ − 1)²)) + (arctan(r/(ρ + 1)) + arctan(r/(ρ − 1)))/(r²ρ²))` on
`Ω = {ρ > 0, ρ ≠ 1}`; the correct value is `2` times this
(`fueterFunkHecke_three_three_inv_one_add_sq`). -/
theorem fueterFunkHecke_three_three_inv_one_add_sq_printed :
    ¬ EqOn (fueterFunkHecke 3 3 0 0 (fun z => 1 / (1 + z ^ 2)) 1 1)
      (fun X =>
        (4 / ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) • 1 -
          (2 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 1) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) *
              ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
                (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) +
            (Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1)) +
              Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1))) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2)) •
            (firstBlockUnit 3 X * secondBlockUnit 3 X))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im ∧ z.im ≠ 1})) := by
  intro h
  have hX := yAxisPoint_mem (c := 2) two_pos (Ξc := {z : ℂ | 0 < z.im ∧ z.im ≠ 1})
    (by norm_num)
  have h0 := eq_zero_of_eq_smul (by norm_num)
    ((fueterFunkHecke_three_three_inv_one_add_sq hX).symm.trans (h hX)).symm
  have hz : euclideanNormSq (0 : EuclideanPoint 3) = 0 := by simp [euclideanNormSq]
  simp [firstBlockUnit, firstBlockPart_yAxisPoint, secondBlockPart_yAxisPoint,
    euclideanNormSq_single, hz] at h0
  norm_num at h0

/-- The values at `diagPoint n`: `r = ρ = 1`, `P₀(x) = 1`, `x² = y² = −1`, `(x y)² = −1`. -/
private theorem diagPoint_values (n : ℕ) :
    Real.sqrt (euclideanNormSq (firstBlockPart 3 (diagPoint n))) = 1 ∧
    Real.sqrt (euclideanNormSq (secondBlockPart (n + 2) (diagPoint n))) = 1 ∧
    firstBlockHom (n + 2) 3
      (cliffordPolynomialRealize (n + 2) (testPoly n) (firstBlockPart 3 (diagPoint n))) = 1 ∧
    firstBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (firstBlockPart 3 (diagPoint n))) *
      firstBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (firstBlockPart 3 (diagPoint n))) =
        (-1 : ℝ) • 1 ∧
    secondBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (secondBlockPart (n + 2) (diagPoint n))) *
      secondBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (secondBlockPart (n + 2) (diagPoint n))) =
        (-1 : ℝ) • 1 ∧
    firstBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (firstBlockPart 3 (diagPoint n))) *
        secondBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (secondBlockPart (n + 2) (diagPoint n))) *
      (firstBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (firstBlockPart 3 (diagPoint n))) *
        secondBlockHom (n + 2) 3 (CliffordAlgebra.ι _ (secondBlockPart (n + 2) (diagPoint n)))) =
        (-1 : ℝ) • 1 := by
  have hr : Real.sqrt (euclideanNormSq (firstBlockPart 3 (diagPoint n))) = 1 := by
    rw [firstBlockPart_diagPoint, euclideanNormSq_single]; simp
  have hρ : Real.sqrt (euclideanNormSq (secondBlockPart (n + 2) (diagPoint n))) = 1 := by
    rw [secondBlockPart_diagPoint, euclideanNormSq_single]; simp
  refine ⟨hr, hρ, ?_, ?_, ?_, ?_⟩
  · rw [firstBlockPart_diagPoint, testPoly_apply]; simp
  · rw [firstBlockHom_mul_self, hr]; norm_num
  · rw [secondBlockHom_mul_self, hρ]; norm_num
  · rw [xy_mul_xy, hr, hρ]; norm_num

/-- **[PS15, Remark 2, p. 10], the second example as printed fails**: for some `P₁` homogeneous
monogenic of degree `1` in `ℝ⁴` with even values (`P₁(x) = x₀ + x₁ e₁e₀`),
`Ft_{4,3}[iz⁴, P₁, 1] ≠ ((r² − 6ρ²)/ρ − (x y/(8ρ³))(r² + 8ρ²)) P₁(x)` on `Ω = {ρ > 0}`; the
correct value is `−π/2` times this (`fueterFunkHecke_four_three_I_mul_pow_four`). -/
theorem fueterFunkHecke_four_three_I_mul_pow_four_printed :
    ¬ ∀ P ∈ homogeneousMonogenicSubmodule 4 1,
      (∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize 4 P x) =
        cliffordPolynomialRealize 4 P x) →
      EqOn (fueterFunkHecke 4 3 0 1 (fun z => I * z ^ 4) P 1)
        (fun X =>
          (((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
              6 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 4 X))) • 1 -
            ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
                (8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 3)) •
              (firstBlockHom 4 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
                secondBlockHom 4 3 (CliffordAlgebra.ι _ (secondBlockPart 4 X)))) *
          firstBlockHom 4 3 (cliffordPolynomialRealize 4 P (firstBlockPart 3 X)))
        (biaxialDomain 4 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro h
  have hX := diagPoint_mem 2
  have e := (fueterFunkHecke_four_three_I_mul_pow_four (testPoly_mem 2) (testPoly_even 2)
    hX).symm.trans (h _ (testPoly_mem 2) (testPoly_even 2) hX)
  dsimp only at e
  rw [smul_mul_assoc] at e
  have h0 := eq_zero_of_eq_smul (by linarith [Real.pi_pos]) e.symm
  obtain ⟨hr, hρ, hQ, -, -, hw⟩ := diagPoint_values 2
  rw [hQ, mul_one, hr, hρ] at h0
  refine smul_one_add_smul_ne_zero euclideanClifford_one_ne_zero hw (a := -5) (b := -9 / 8)
    (by norm_num) ?_
  rw [← h0]
  module

/-- **[PS15, p. 11], the second example as printed fails**: for some `P₁` homogeneous monogenic
of degree `1` in `ℝ³` with even values (`P₁(x) = x₀ + x₁ e₁e₀`),
`Ft_{3,3}[z⁷, P₁, 1] ≠ (3x⁴ + 4x³y − 14x²y² − (28/5) x y³ + 7y⁴) P₁(x)` on `Ω = {ρ > 0}`; the
correct value is `−8` times this (`fueterFunkHecke_three_three_pow_seven`). -/
theorem fueterFunkHecke_three_three_pow_seven_printed :
    ¬ ∀ P ∈ homogeneousMonogenicSubmodule 3 1,
      (∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize 3 P x) =
        cliffordPolynomialRealize 3 P x) →
      EqOn (fueterFunkHecke 3 3 0 1 (fun z => z ^ 7) P 1)
        (fun X =>
          ((3 : ℝ) • firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 4 +
            (4 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 3 *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
            (14 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2) -
            (28 / 5 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 3) +
            (7 : ℝ) • secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 4) *
          firstBlockHom 3 3 (cliffordPolynomialRealize 3 P (firstBlockPart 3 X)))
        (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := by
  intro h
  have hX := diagPoint_mem 1
  have e := (fueterFunkHecke_three_three_pow_seven (testPoly_mem 1) (testPoly_even 1)
    hX).symm.trans (h _ (testPoly_mem 1) (testPoly_even 1) hX)
  dsimp only at e
  rw [smul_mul_assoc] at e
  have h0 := eq_zero_of_eq_smul (by norm_num) e.symm
  obtain ⟨-, -, hQ, hx, hy, hw⟩ := diagPoint_values 1
  rw [hQ, mul_one] at h0
  set x := firstBlockHom (1 + 2) 3 (CliffordAlgebra.ι _ (firstBlockPart 3 (diagPoint 1)))
  set y := secondBlockHom (1 + 2) 3 (CliffordAlgebra.ι _ (secondBlockPart (1 + 2) (diagPoint 1)))
  have e1 : x ^ 4 = (1 : ℝ) • 1 := by
    rw [show x ^ 4 = x * x * (x * x) by noncomm_ring, hx, smul_mul_smul_comm, one_mul]
    norm_num
  have e2 : x ^ 3 * y = (-1 : ℝ) • (x * y) := by
    rw [show x ^ 3 * y = x * x * (x * y) by noncomm_ring, hx, smul_mul_assoc, one_mul]
  have e3 : x ^ 2 * y ^ 2 = (1 : ℝ) • 1 := by
    rw [show x ^ 2 * y ^ 2 = x * x * (y * y) by noncomm_ring, hx, hy, smul_mul_smul_comm,
      one_mul]
    norm_num
  have e4 : x * y ^ 3 = (-1 : ℝ) • (x * y) := by
    rw [show x * y ^ 3 = x * y * (y * y) by noncomm_ring, hy, mul_smul_comm, mul_one]
  have e5 : y ^ 4 = (1 : ℝ) • 1 := by
    rw [show y ^ 4 = y * y * (y * y) by noncomm_ring, hy, smul_mul_smul_comm, one_mul]
    norm_num
  rw [e1, e2, e3, e4, e5] at h0
  refine smul_one_add_smul_ne_zero euclideanClifford_one_ne_zero hw (a := -4) (b := 8 / 5)
    (by norm_num) ?_
  rw [← h0]
  module

end Printed

end CliffordAnalysis
