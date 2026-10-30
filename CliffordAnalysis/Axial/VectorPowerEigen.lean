/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AxialExponential
public import CliffordAnalysis.Smooth.SphereReflection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The power functions `x^α` and the eigenfunctions `Eₖ(−λx) Pₖ(x)` of `∂ₓ`

Two pieces of [DSS92, III.2] that the CK extensions of the neighbouring modules start from or end
with, on `ℝⁿ` with values in `Cl_{0,n}`, `ρ = |x|`, `ω = x/|x|`, `ω² = −1`.

**The function `x^α`** [DSS92, III.2.3, I, pp. 317–319]. For `x ≠ 0` the candidates `p_α(x)` for
`x^α` are asked to satisfy `(P.1)` `p_α p_β = p_{α+β}` and `(P.2)` `p_s(x) = xˢ`, `s ∈ ℤ`, and to
be of the form `(P.3)` `A_α(ρ) + ω B_α(ρ)`. Written `ρ^α (cos θ + ω sin θ)` (`vecPolar`):

* `vecPolar_mul` — `ρ^α e^{θω} · ρ^β e^{φω} = ρ^{α+β} e^{(θ+φ)ω}`, the whole computation, by
  `ω² = −1`;
* `vectorPowerBranch` — the source's `p_α^{(j)}(x) = ρ^α (cos(2j + ½)πα + ω sin(2j + ½)πα)`,
  `j ∈ ℤ`, the `ℝ_{0,m}`-valued solutions it singles out from (2.6);
  `vectorPowerBranch_mul` — `(P.1)`; `vectorPowerBranch_intCast` — `(P.2)`: `p_s^{(j)}(x)` is the
  `s`-th power of the unit `x` of `Cl_{0,n}` for every `s ∈ ℤ`, its inverse being
  `x⁻¹ = −x/|x|²`; `vecPolar_mul_vectorPowerBranch_zero` — `p_α^{(j)}(x) = exp(2jπωα) x^α`
  [p. 319];
* `exists_eq_vectorPowerBranch_of_continuous` — **the general solution** [(2.4)–(2.6), p. 318]:
  a family `p_α = A_α + ω B_α` with `A`, `B` continuous in `α`, `(P.1)` and `p_1 = x` is one of
  the `p^{(j)}`; through the continuous solutions of Cauchy's exponential equation
  `z(α + β) = z(α) z(β)` in `ℂ` (`exists_eq_cexp_of_continuous_of_map_add`), `z = A + iρB`;
* `vectorPower` — **(2.7)** `x^α = p_α^{(0)}(x) = ρ^α (cos(πα/2) + ω sin(πα/2))`, with
  `vectorPower_mul`, `vectorPower_intCast`, `vectorPower_natCast` (`x^s = xˢ`, `s ∈ ℕ`);
* `vectorPowerNeg` — **(2.8)** `(−x)^α = ρ^α (cos(πα/2) − ω sin(πα/2))`, which is `x^α` taken at
  `−x` (`vectorPowerNeg_eq`), so it satisfies `(P.1)` and `(P.2)'` `p_s(x) = (−x)ˢ`
  (`vectorPowerNeg_mul`, `vectorPowerNeg_natCast`);
* `vectorPower_mul_realize` — `x^α Pₖ(x) = ρ^{α+k} (cos(πα/2) + ω sin(πα/2)) Pₖ(ω)` [p. 319].

The source works with `ℂ ⊗ ℝ_{0,m}`-valued `A_α`, `B_α` and the idempotents `Ω_± = (1 ∓ iω)/2`;
here `A_α`, `B_α` are real, at a fixed `x`, which gives the real branches `ℓ = 0` of (2.6), the
ones it keeps, and the complex `p²_α` of (2.3) is not taken. (2.4) is Cauchy's exponential
equation in `α`, whose solutions are the source's exponentials only under a regularity in `α` it
does not state; continuity in `α` is assumed for the general solution.

**Eigenfunctions of `∂ₓ`** [DSS92, III.2.4, p. 327]. With `Eₖ` the axially exponential function
(`Axial/AxialExponential.lean`) and `Pₖ ∈ M⁺(k)`, `(∂ₓ + 1) Eₖ(x) Pₖ(x) = 0` gives
`(∂ₓ − λ) Eₖ(−λx) Pₖ(x) = 0` on all of `ℝⁿ`:

* `axialEigenfunction` — `Eₖ(−λy) Pₖ(y)`, the `Pₖ` factor at `y`, not at `−λy`
  (`axialEigenfunction_apply`);
* `smoothDirac_axialEigenfunction` — **`∂ₓ [Eₖ(−λx) Pₖ(x)] = λ Eₖ(−λx) Pₖ(x)`**, `λ ≠ 0` real,
  `n + 2k ≥ 1`: a global eigenfunction of the Dirac operator with eigenvalue `λ`.

The source's `λ` is complex and its `Pₖ` complex-valued; here `λ` is real and `Pₖ` is
`Cl_{0,n}`-valued. Its closing claim, that every real analytic eigenfunction is a series
`∑ₖ Eₖ(−λx) Pₖ(x)`, is `Axial/EigenExpansion.lean`, degree by degree.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The power functions `x^α` -/

section Powers

/-- `ρ^α (cos θ + ω sin θ) = ρ^α e^{θω}`, `ρ = |x|`, `ω = x/|x|`, written
`ρ^α cos θ + ρ^{α−1} sin θ · x` [DSS92, III.2.3, (2.2), p. 317]. -/
def vecPolar (x : EuclideanPoint n) (α θ : ℝ) : EuclideanCliffordAlgebra n :=
  (euclideanSqNorm x ^ (α / 2) * cos θ) • (1 : EuclideanCliffordAlgebra n) +
    (euclideanSqNorm x ^ ((α - 1) / 2) * sin θ) • CliffordAlgebra.ι (euclideanQuadraticForm n) x

/-- `(a + b e)(c + d e) = (ac − bdr) + (ad + bc) e` when `e² = −r`. -/
theorem polar_mul_aux (r a b c d : ℝ) (e : EuclideanCliffordAlgebra n)
    (hee : e * e = (-r) • (1 : EuclideanCliffordAlgebra n)) :
    (a • (1 : EuclideanCliffordAlgebra n) + b • e) * (c • 1 + d • e) =
      (a * c - b * d * r) • (1 : EuclideanCliffordAlgebra n) + (a * d + b * c) • e := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hee, smul_smul]
  module

/-- **The product rule** `ρ^α e^{θω} ρ^β e^{φω} = ρ^{α+β} e^{(θ+φ)ω}`, `x ≠ 0`, by `ω² = −1`
[DSS92, III.2.3, (2.2), p. 317]. -/
theorem vecPolar_mul {x : EuclideanPoint n} (hx : x ≠ 0) (α β θ ψ : ℝ) :
    vecPolar x α θ * vecPolar x β ψ = vecPolar x (α + β) (θ + ψ) := by
  have hr : 0 < euclideanSqNorm x :=
    (euclideanSqNorm_nonneg x).lt_of_ne' fun h => hx (euclideanSqNorm_eq_zero_iff.1 h)
  have h1 : euclideanSqNorm x ^ (α / 2) * euclideanSqNorm x ^ (β / 2) =
      euclideanSqNorm x ^ ((α + β) / 2) := by
    rw [← rpow_add hr]; congr 1; ring
  have h2 : euclideanSqNorm x ^ (α / 2) * euclideanSqNorm x ^ ((β - 1) / 2) =
      euclideanSqNorm x ^ ((α + β - 1) / 2) := by
    rw [← rpow_add hr]; congr 1; ring
  have h3 : euclideanSqNorm x ^ ((α - 1) / 2) * euclideanSqNorm x ^ (β / 2) =
      euclideanSqNorm x ^ ((α + β - 1) / 2) := by
    rw [← rpow_add hr]; congr 1; ring
  have h4 : euclideanSqNorm x ^ ((α - 1) / 2) * euclideanSqNorm x ^ ((β - 1) / 2) *
      euclideanSqNorm x = euclideanSqNorm x ^ ((α + β) / 2) := by
    have h := rpow_add hr ((α - 1) / 2 + (β - 1) / 2) 1
    rw [rpow_one] at h
    rw [← rpow_add hr, ← h]; congr 1; ring
  rw [vecPolar, vecPolar, polar_mul_aux _ _ _ _ _ _ (ι_mul_ι_self x), vecPolar, cos_add, sin_add]
  congr 2
  · linear_combination (cos θ * cos ψ) * h1 - (sin θ * sin ψ) * h4
  · linear_combination (cos θ * sin ψ) * h2 + (sin θ * cos ψ) * h3

/-- `ρ^α e^{0ω} = ρ^α`. -/
theorem vecPolar_angle_zero (x : EuclideanPoint n) (α : ℝ) :
    vecPolar x α 0 = euclideanSqNorm x ^ (α / 2) • (1 : EuclideanCliffordAlgebra n) := by
  simp [vecPolar]

/-- `ρ⁰ e^{0ω} = 1`. -/
theorem vecPolar_zero_zero (x : EuclideanPoint n) : vecPolar x 0 0 = 1 := by
  simp [vecPolar]

/-- `ρ e^{(π/2 + 2πj)ω} = x`. -/
theorem vecPolar_one_of_angle (x : EuclideanPoint n) (j : ℤ) :
    vecPolar x 1 (π / 2 + j * (2 * π)) = CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  simp [vecPolar, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- **The branch `p_α^{(j)}`** [DSS92, III.2.3, p. 319]:
`p_α^{(j)}(x) = ρ^α (cos(2j + ½)πα + ω sin(2j + ½)πα)`, `j ∈ ℤ`, the real solutions of (2.6). -/
def vectorPowerBranch (j : ℤ) (x : EuclideanPoint n) (α : ℝ) : EuclideanCliffordAlgebra n :=
  vecPolar x α ((2 * j + 1 / 2) * π * α)

/-- **`(P.1)` for `p^{(j)}`**: `p_α^{(j)}(x) p_β^{(j)}(x) = p_{α+β}^{(j)}(x)`, `x ≠ 0`
[DSS92, III.2.3, (P.1), pp. 317–319]. -/
theorem vectorPowerBranch_mul (j : ℤ) {x : EuclideanPoint n} (hx : x ≠ 0) (α β : ℝ) :
    vectorPowerBranch j x α * vectorPowerBranch j x β = vectorPowerBranch j x (α + β) := by
  rw [vectorPowerBranch, vectorPowerBranch, vecPolar_mul hx, vectorPowerBranch, mul_add]

/-- `p_0^{(j)}(x) = 1`. -/
theorem vectorPowerBranch_zero (j : ℤ) (x : EuclideanPoint n) : vectorPowerBranch j x 0 = 1 := by
  rw [vectorPowerBranch, mul_zero, vecPolar_zero_zero]

/-- `p_1^{(j)}(x) = x`. -/
theorem vectorPowerBranch_one (j : ℤ) (x : EuclideanPoint n) :
    vectorPowerBranch j x 1 = CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  rw [vectorPowerBranch, ← vecPolar_one_of_angle x j]
  congr 1
  ring

/-- **A nonzero vector is a unit** of `Cl_{0,n}`, its inverse `p_{−1}^{(0)}(x) = −x/|x|²`. -/
def vectorUnit {x : EuclideanPoint n} (hx : x ≠ 0) : (EuclideanCliffordAlgebra n)ˣ where
  val := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  inv := vectorPowerBranch 0 x (-1)
  val_inv := by
    rw [← vectorPowerBranch_one 0 x, vectorPowerBranch_mul 0 hx, add_neg_cancel,
      vectorPowerBranch_zero]
  inv_val := by
    rw [← vectorPowerBranch_one 0 x, vectorPowerBranch_mul 0 hx, neg_add_cancel,
      vectorPowerBranch_zero]

/-- The inverse of the unit `x` is `p_{−1}^{(j)}(x)` for every branch. -/
theorem vectorPowerBranch_neg_one (j : ℤ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    vectorPowerBranch j x (-1) = ↑(vectorUnit hx)⁻¹ := by
  have h : vectorPowerBranch j x (-1) * CliffordAlgebra.ι (euclideanQuadraticForm n) x = 1 := by
    rw [← vectorPowerBranch_one j x, vectorPowerBranch_mul j hx, neg_add_cancel,
      vectorPowerBranch_zero]
  calc vectorPowerBranch j x (-1)
      = vectorPowerBranch j x (-1) * (↑(vectorUnit hx) * ↑(vectorUnit hx)⁻¹) := by simp
    _ = ↑(vectorUnit hx)⁻¹ := by rw [← mul_assoc]; exact h.symm ▸ one_mul _

/-- **`(P.2)` for `p^{(j)}`**: `p_s^{(j)}(x) = xˢ` for every `s ∈ ℤ`, the power of the unit `x`
of `Cl_{0,n}`, `x ≠ 0` [DSS92, III.2.3, (P.2), pp. 317–319]. -/
theorem vectorPowerBranch_intCast (j : ℤ) {x : EuclideanPoint n} (hx : x ≠ 0) (s : ℤ) :
    vectorPowerBranch j x (s : ℝ) = ↑(vectorUnit hx ^ s) := by
  induction s using Int.induction_on with
  | zero => simp [vectorPowerBranch_zero]
  | succ s ih =>
      rw [zpow_add_one, Units.val_mul, ← ih]
      push_cast
      rw [← vectorPowerBranch_mul j hx, vectorPowerBranch_one]
      rfl
  | pred s ih =>
      rw [zpow_sub_one, Units.val_mul, ← ih]
      push_cast
      rw [sub_eq_add_neg, ← vectorPowerBranch_mul j hx, vectorPowerBranch_neg_one j hx]

/-- **`p_α^{(j)}(x) = exp(2jπωα) x^α`** [DSS92, III.2.3, p. 319]: the branch is `x^α` turned by
the angle `2jπα`. -/
theorem vecPolar_mul_vectorPowerBranch_zero (j : ℤ) {x : EuclideanPoint n} (hx : x ≠ 0) (α : ℝ) :
    vecPolar x 0 (2 * j * π * α) * vectorPowerBranch 0 x α = vectorPowerBranch j x α := by
  rw [vectorPowerBranch, vecPolar_mul hx, zero_add, vectorPowerBranch]
  congr 1
  push_cast
  ring

/-- **Continuous solutions of Cauchy's exponential equation**: a continuous `z : ℝ → ℂ` with
`z(a + b) = z(a) z(b)` and `z(0) = 1` is `a ↦ e^{κa}`. Through `z(a) ∫₀^δ z = ∫ₐ^{a+δ} z`, with
`∫₀^δ z ≠ 0` for small `δ`, `z` is differentiable with `z' = κ z`. The step behind (2.4)
[DSS92, III.2.3, (2.4), p. 318]. -/
theorem exists_eq_cexp_of_continuous_of_map_add {z : ℝ → ℂ} (hz : Continuous z)
    (hmul : ∀ a b, z (a + b) = z a * z b) (h0 : z 0 = 1) :
    ∃ κ : ℂ, ∀ a, z a = Complex.exp (κ * a) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuous_iff.1 hz 0 (1 / 2) (by norm_num)
  set δ : ℝ := δ₀ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hint : ∀ a b : ℝ, IntervalIntegrable z MeasureTheory.volume a b :=
    fun a b => hz.intervalIntegrable a b
  set c : ℂ := ∫ t in (0 : ℝ)..δ, z t with hcdef
  have hc : c ≠ 0 := by
    have hle : ‖∫ t in (0 : ℝ)..δ, (z t - 1)‖ ≤ 1 / 2 * |δ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hδ.le] at ht
      have hd : dist t 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
      have := hball t hd
      rw [h0, dist_eq_norm] at this
      exact this.le
    rw [intervalIntegral.integral_sub (hint 0 δ) intervalIntegrable_const,
      intervalIntegral.integral_const, ← hcdef, sub_zero, abs_of_pos hδ] at hle
    intro hc0
    rw [hc0, zero_sub, norm_neg, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hδ] at hle
    linarith
  set F : ℝ → ℂ := fun u => ∫ t in (0 : ℝ)..u, z t
  have hF : ∀ u, HasDerivAt F (z u) u := fun u => (hz.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hzc : ∀ a, z a = (F (a + δ) - F a) * c⁻¹ := fun a => by
    rw [← div_eq_mul_inv, eq_div_iff hc]
    have h1 : ∫ t in (0 : ℝ)..δ, z (a + t) = z a * c := by
      simp only [hmul, intervalIntegral.integral_const_mul, hcdef]
    rw [← h1, intervalIntegral.integral_comp_add_left, add_zero,
      intervalIntegral.integral_interval_sub_left (hint 0 (a + δ)) (hint 0 a)]
  set κ : ℂ := (z δ - 1) / c
  have hderiv : ∀ a, HasDerivAt z (κ * z a) a := fun a => by
    have h := ((HasDerivAt.comp_add_const a δ (hF (a + δ))).sub (hF a)).mul_const c⁻¹
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hzc y)).congr_deriv ?_
    rw [hmul]
    simp only [κ]
    ring
  refine ⟨κ, fun a => ?_⟩
  set g : ℝ → ℂ := fun u => z u * Complex.exp (-κ * u)
  have hg : ∀ u, HasDerivAt g 0 u := fun u => by
    have he : HasDerivAt (fun u : ℝ => Complex.exp (-κ * u)) (Complex.exp (-κ * u) * -κ) u := by
      have hl : HasDerivAt (fun u : ℝ => -κ * (u : ℂ)) (-κ) u := by
        simpa using (hasDerivAt_id (u : ℝ)).ofReal_comp.const_mul (-κ)
      exact hl.cexp
    convert (hderiv u).mul he using 1
    ring
  have hconst : g a = g 0 := is_const_of_deriv_eq_zero
    (fun u => (hg u).differentiableAt) (fun u => (hg u).deriv) a 0
  simp only [g, h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hconst
  rw [← mul_one (z a), ← Complex.exp_zero, show (0 : ℂ) = -κ * a + κ * a by ring,
    Complex.exp_add, ← mul_assoc, hconst, one_mul]

/-- `1` and a nonzero vector `x` are linearly independent in `Cl_{0,n}`: `a + b x = 0` forces
`a = b = 0`, since `(a − b x)(a + b x) = a² + b²|x|²`. -/
theorem eq_zero_of_smul_one_add_smul_ι_eq_zero {x : EuclideanPoint n} (hx : x ≠ 0) {a b : ℝ}
    (h : a • (1 : EuclideanCliffordAlgebra n) + b • CliffordAlgebra.ι (euclideanQuadraticForm n) x
      = 0) : a = 0 ∧ b = 0 := by
  have hr : 0 < euclideanSqNorm x :=
    (euclideanSqNorm_nonneg x).lt_of_ne' fun h => hx (euclideanSqNorm_eq_zero_iff.1 h)
  have hne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
    rw [← euclideanCliffordBasis_empty]
    exact (euclideanCliffordBasis n).ne_zero ∅
  have h2 := congrArg (fun y => (a • (1 : EuclideanCliffordAlgebra n) +
    (-b) • CliffordAlgebra.ι (euclideanQuadraticForm n) x) * y) h
  simp only [mul_zero] at h2
  rw [polar_mul_aux _ _ _ _ _ _ (ι_mul_ι_self x),
    show a * b + -b * a = 0 by ring, zero_smul, add_zero] at h2
  have h3 : a * a - -b * b * euclideanSqNorm x = 0 := by
    rcases smul_eq_zero.1 h2 with h4 | h4
    · exact h4
    · exact absurd h4 hne
  have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  exact ⟨mul_self_eq_zero.1 ha, mul_self_eq_zero.1 hb⟩

/-- Equal coefficients from `a + b x = a' + b' x`, `x ≠ 0`. -/
theorem coeff_eq_of_smul_one_add_smul_ι_eq {x : EuclideanPoint n} (hx : x ≠ 0) {a b a' b' : ℝ}
    (h : a • (1 : EuclideanCliffordAlgebra n) + b • CliffordAlgebra.ι (euclideanQuadraticForm n) x
      = a' • (1 : EuclideanCliffordAlgebra n) +
        b' • CliffordAlgebra.ι (euclideanQuadraticForm n) x) :
    a = a' ∧ b = b' := by
  have h' : (a - a') • (1 : EuclideanCliffordAlgebra n) +
      (b - b') • CliffordAlgebra.ι (euclideanQuadraticForm n) x = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, h, sub_self]
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_one_add_smul_ι_eq_zero hx h'
  exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩

/-- The general solution of `(P.1)`, `(P.2)`, `(P.3)`, in the coefficients of `1` and `x`. -/
theorem exists_eq_vectorPowerBranch_of_continuous' {x : EuclideanPoint n} (hx : x ≠ 0)
    {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hP1 : ∀ α β, (A α • (1 : EuclideanCliffordAlgebra n) +
        B α • CliffordAlgebra.ι (euclideanQuadraticForm n) x) *
        (A β • (1 : EuclideanCliffordAlgebra n) +
          B β • CliffordAlgebra.ι (euclideanQuadraticForm n) x) =
      A (α + β) • (1 : EuclideanCliffordAlgebra n) +
        B (α + β) • CliffordAlgebra.ι (euclideanQuadraticForm n) x)
    (hP2 : A 1 • (1 : EuclideanCliffordAlgebra n) +
        B 1 • CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      CliffordAlgebra.ι (euclideanQuadraticForm n) x) :
    ∃ j : ℤ, ∀ α, A α • (1 : EuclideanCliffordAlgebra n) +
        B α • CliffordAlgebra.ι (euclideanQuadraticForm n) x = vectorPowerBranch j x α := by
  have hr : 0 < euclideanSqNorm x :=
    (euclideanSqNorm_nonneg x).lt_of_ne' fun h => hx (euclideanSqNorm_eq_zero_iff.1 h)
  set r := euclideanSqNorm x with hrdef
  set ρ : ℝ := r ^ (1 / 2 : ℝ) with hρdef
  have hρ : 0 < ρ := rpow_pos_of_pos hr _
  have hρ2 : ρ * ρ = r := by
    rw [hρdef, ← rpow_add hr]; norm_num
  have hrec : ∀ α β, A (α + β) = A α * A β - B α * B β * r ∧
      B (α + β) = A α * B β + B α * A β := fun α β => by
    have h := hP1 α β
    rw [polar_mul_aux _ _ _ _ _ _ (ι_mul_ι_self x)] at h
    obtain ⟨h1, h2⟩ := coeff_eq_of_smul_one_add_smul_ι_eq hx h
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨hA1, hB1⟩ : A 1 = 0 ∧ B 1 = 1 :=
    coeff_eq_of_smul_one_add_smul_ι_eq hx (hP2.trans (by simp))
  set z : ℝ → ℂ := fun α => (A α : ℂ) + ((B α * ρ : ℝ) : ℂ) * Complex.I with hzdef
  have hz : Continuous z := by fun_prop
  have hmul : ∀ a b, z (a + b) = z a * z b := fun a b => by
    obtain ⟨h1, h2⟩ := hrec a b
    apply Complex.ext <;> simp [z, h1, h2, ← hρ2] <;> ring
  have hz1 : z 1 = (ρ : ℂ) * Complex.I := by simp [z, hA1, hB1]
  have hz0 : z 0 = 1 := by
    have h := hmul 1 0
    rw [add_zero] at h
    have hne : z 1 ≠ 0 := by
      rw [hz1]; exact mul_ne_zero (by exact_mod_cast hρ.ne') Complex.I_ne_zero
    exact (mul_eq_left₀ hne).1 h.symm
  obtain ⟨κ, hκ⟩ := exists_eq_cexp_of_continuous_of_map_add hz hmul hz0
  have hexp : Complex.exp κ = Complex.exp ((Real.log ρ : ℂ) + (π / 2 : ℝ) * Complex.I) := by
    have h := hκ 1
    rw [Complex.ofReal_one, mul_one, hz1] at h
    rw [← h, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  refine ⟨j, fun α => ?_⟩
  set θ : ℝ := (2 * j + 1 / 2) * π * α with hθ
  have hw : κ * α = ((α * Real.log ρ : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
    rw [hj, hθ]; push_cast; ring
  have hre := congrArg Complex.re (hκ α)
  have him := congrArg Complex.im (hκ α)
  rw [hw, Complex.exp_re] at hre
  rw [hw, Complex.exp_im] at him
  simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hre him
  have hpow : Real.exp (α * Real.log ρ) = r ^ (α / 2) := by
    rw [hρdef, Real.log_rpow hr, rpow_def_of_pos hr]
    congr 1; ring
  have hpow' : r ^ (α / 2) = r ^ ((α - 1) / 2) * ρ := by
    rw [hρdef, ← rpow_add hr]; congr 1; ring
  rw [hpow] at hre him
  rw [vectorPowerBranch, vecPolar, ← hθ, hre]
  congr 2
  rw [hpow'] at him
  exact mul_right_cancel₀ hρ.ne' (by linarith [him])
/-- **The general solution of `(P.1)`, `(P.2)`, `(P.3)`** [DSS92, III.2.3, (2.4)–(2.6), p. 318]:
for `x ≠ 0` and continuous real `A`, `B`, if `p_α = A_α + ω B_α`, `ω = x/|x|`, satisfies
`p_α p_β = p_{α+β}` and `p_1 = x`, then `p_α = p_α^{(j)}(x)` for one `j ∈ ℤ` and all `α`. The source
solves (2.4) as `p_α^±(x) = ρ^α exp((2j ± ½)πiα)` with no regularity in `α`; continuity is
assumed here, without it Cauchy's equation has other solutions. Of `(P.2)` only `s = 1` is
used. -/
theorem exists_eq_vectorPowerBranch_of_continuous {x : EuclideanPoint n} (hx : x ≠ 0)
    {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hP1 : ∀ α β, (A α • (1 : EuclideanCliffordAlgebra n) + B α •
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanSqNorm x))⁻¹ • x)) *
        (A β • (1 : EuclideanCliffordAlgebra n) + B β •
          CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanSqNorm x))⁻¹ • x)) =
      A (α + β) • (1 : EuclideanCliffordAlgebra n) + B (α + β) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanSqNorm x))⁻¹ • x))
    (hP2 : A 1 • (1 : EuclideanCliffordAlgebra n) + B 1 •
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanSqNorm x))⁻¹ • x) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) x) :
    ∃ j : ℤ, ∀ α, A α • (1 : EuclideanCliffordAlgebra n) + B α •
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanSqNorm x))⁻¹ • x) =
      vectorPowerBranch j x α := by
  have hω : ∀ b : ℝ, b • CliffordAlgebra.ι (euclideanQuadraticForm n)
      ((Real.sqrt (euclideanSqNorm x))⁻¹ • x) =
      (b * (Real.sqrt (euclideanSqNorm x))⁻¹) • CliffordAlgebra.ι (euclideanQuadraticForm n) x :=
    fun b => by rw [map_smul, smul_smul]
  simp only [hω] at hP1 hP2 ⊢
  exact exists_eq_vectorPowerBranch_of_continuous' hx hA (hB.mul continuous_const) hP1 hP2

/-- **The power function `x^α`** (2.7) [DSS92, III.2.3, (2.7), p. 319]:
`x^α = ρ^α (cos(πα/2) + ω sin(πα/2))`. -/
def vectorPower (x : EuclideanPoint n) (α : ℝ) : EuclideanCliffordAlgebra n :=
  (euclideanSqNorm x ^ (α / 2) * cos (π * α / 2)) • (1 : EuclideanCliffordAlgebra n) +
    (euclideanSqNorm x ^ ((α - 1) / 2) * sin (π * α / 2)) •
      CliffordAlgebra.ι (euclideanQuadraticForm n) x

/-- `x^α = p_α^{(0)}(x)` [DSS92, III.2.3, (2.7), p. 319]. -/
theorem vectorPower_eq_vectorPowerBranch (x : EuclideanPoint n) (α : ℝ) :
    vectorPower x α = vectorPowerBranch 0 x α := by
  rw [vectorPower, vectorPowerBranch, vecPolar]
  congr 4 <;> push_cast <;> ring

/-- **`(P.1)`**: `x^α x^β = x^{α+β}`, `x ≠ 0` [DSS92, III.2.3, (P.1), (2.7), pp. 317–319]. -/
theorem vectorPower_mul {x : EuclideanPoint n} (hx : x ≠ 0) (α β : ℝ) :
    vectorPower x α * vectorPower x β = vectorPower x (α + β) := by
  simp only [vectorPower_eq_vectorPowerBranch, vectorPowerBranch_mul 0 hx]

/-- **`(P.2)`**: `x^s` is the `s`-th power of the unit `x`, `s ∈ ℤ`, `x ≠ 0`
[DSS92, III.2.3, (P.2), (2.7), pp. 317–319]. -/
theorem vectorPower_intCast {x : EuclideanPoint n} (hx : x ≠ 0) (s : ℤ) :
    vectorPower x (s : ℝ) = ↑(vectorUnit hx ^ s) := by
  rw [vectorPower_eq_vectorPowerBranch, vectorPowerBranch_intCast 0 hx]

/-- **`(P.2)` for `s ∈ ℕ`**: `x^s = xˢ`, the power in `Cl_{0,n}`, for every `x` [DSS92, III.2.3,
(P.2), p. 317]; at `x = 0` both sides are `0` for `s ≥ 1`. -/
theorem vectorPower_natCast (x : EuclideanPoint n) (s : ℕ) :
    vectorPower x (s : ℝ) = CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ s := by
  by_cases hx : x = 0
  · subst hx
    rcases s with _ | s
    · simp [vectorPower]
    · simp [vectorPower, euclideanSqNorm, euclideanNormSq]
      left
      exact zero_rpow (by positivity)
  · have h := vectorPower_intCast hx (s : ℤ)
    rw [Int.cast_natCast] at h
    rw [h, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl

/-- **The power function `(−x)^α`** (2.8) [DSS92, III.2.3, (2.8), p. 319]:
`(−x)^α = ρ^α (cos(πα/2) − ω sin(πα/2))`. -/
def vectorPowerNeg (x : EuclideanPoint n) (α : ℝ) : EuclideanCliffordAlgebra n :=
  (euclideanSqNorm x ^ (α / 2) * cos (π * α / 2)) • (1 : EuclideanCliffordAlgebra n) -
    (euclideanSqNorm x ^ ((α - 1) / 2) * sin (π * α / 2)) •
      CliffordAlgebra.ι (euclideanQuadraticForm n) x

/-- **`(−x)^α` is `x^α` at `−x`**: `ρ` is even and `ω` odd. -/
theorem vectorPowerNeg_eq (x : EuclideanPoint n) (α : ℝ) :
    vectorPowerNeg x α = vectorPower (-x) α := by
  have hsq : euclideanSqNorm (-x) = euclideanSqNorm x := by
    simp [euclideanSqNorm, euclideanNormSq]
  rw [vectorPowerNeg, vectorPower, hsq, map_neg, smul_neg, sub_eq_add_neg]

/-- **`(P.1)` for `(−x)^α`**: `(−x)^α (−x)^β = (−x)^{α+β}`, `x ≠ 0`
[DSS92, III.2.3, (2.8), p. 319]. -/
theorem vectorPowerNeg_mul {x : EuclideanPoint n} (hx : x ≠ 0) (α β : ℝ) :
    vectorPowerNeg x α * vectorPowerNeg x β = vectorPowerNeg x (α + β) := by
  simp only [vectorPowerNeg_eq, vectorPower_mul (neg_ne_zero.2 hx)]

/-- **`(P.2)'`**: `(−x)^s = (−x)ˢ`, `s ∈ ℕ` [DSS92, III.2.3, (2.8) and (P.2)', p. 319]. -/
theorem vectorPowerNeg_natCast (x : EuclideanPoint n) (s : ℕ) :
    vectorPowerNeg x (s : ℝ) = (-CliffordAlgebra.ι (euclideanQuadraticForm n) x) ^ s := by
  rw [vectorPowerNeg_eq, vectorPower_natCast, map_neg]

/-- **`x^α Pₖ(x) = ρ^{α+k} (cos(πα/2) + ω sin(πα/2)) Pₖ(ω)`**, `x ≠ 0`, `Pₖ` homogeneous of
degree `k` [DSS92, III.2.3, p. 319]. -/
theorem vectorPower_mul_realize {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) (α : ℝ) :
    vectorPower x α * cliffordPolynomialRealize n P x =
      euclideanSqNorm x ^ ((α + k) / 2) •
        (vecPolar (euclideanSqNorm x ^ (-(1 / 2 : ℝ)) • x) 0 (π * α / 2) *
          cliffordPolynomialRealize n P (euclideanSqNorm x ^ (-(1 / 2 : ℝ)) • x)) := by
  have hr : 0 < euclideanSqNorm x :=
    (euclideanSqNorm_nonneg x).lt_of_ne' fun h => hx (euclideanSqNorm_eq_zero_iff.1 h)
  set r := euclideanSqNorm x with hrdef
  set c : ℝ := r ^ (-(1 / 2 : ℝ))
  have hsq : euclideanSqNorm (c • x) = c ^ 2 * r := by
    simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, r]
  have hc2 : c ^ 2 * r = 1 := by
    rw [← rpow_natCast, ← rpow_mul hr.le]
    norm_num
    rw [← rpow_add_one hr.ne'] ; norm_num
  have hP' := cliffordPolynomialRealize_smul_of_mem_homogeneous hP c x
  rw [hP', vecPolar, hsq, hc2, one_rpow, one_rpow, map_smul]
  have hck : r ^ ((α + k) / 2) * c ^ k = r ^ (α / 2) := by
    rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_add hr]; congr 1; ring
  have hck' : r ^ ((α + k) / 2) * c ^ k * c = r ^ ((α - 1) / 2) := by
    rw [← rpow_natCast, ← rpow_mul hr.le, ← rpow_add hr]
    conv_lhs => rw [show r ^ ((α + k) / 2 + -(1 / 2) * (k : ℝ)) * r ^ (-(1 / 2 : ℝ)) =
      r ^ ((α + k) / 2 + -(1 / 2) * (k : ℝ)) * r ^ (-(1 / 2 : ℝ)) from rfl]
    rw [← rpow_add hr]; congr 1; ring
  rw [vectorPower, ← hrdef]
  simp only [one_mul, add_mul, mul_smul_comm, smul_mul_assoc,
    smul_add, smul_smul]
  congr 1
  · congr 1
    linear_combination -cos (π * α / 2) * hck
  · congr 1
    linear_combination -sin (π * α / 2) * hck'

end Powers

/-! ## Eigenfunctions of the Dirac operator -/

section Eigen

/-- **`Eₖ(−λy) Pₖ(y)`** [DSS92, III.2.4, p. 327], `Eₖ` the axially exponential function of degree
`k` on `x₀ = 0`: the axially exponential function with right factor `x ↦ Q((−λ)⁻¹ x)`, taken at
`(0, −λy)`, so that the right factor is `Q(y)` (`axialEigenfunction_apply`). -/
def axialEigenfunction (n k : ℕ) (lam : ℝ) (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => axialExponential n k (fun x => Q ((-lam)⁻¹ • x)) (0, (-lam) • y)

/-- The right factor of `axialEigenfunction` is `Q(y)`: it is `Eₖ(−λy)` times `Q(y)`. -/
theorem axialEigenfunction_apply {k : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) (y : EuclideanPoint n) :
    axialEigenfunction n k lam Q y = axialExponential n k (fun _ => Q y) (0, (-lam) • y) := by
  simp only [axialEigenfunction, axialExponential, smoothAxialMul, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.2 hlam), one_smul]

/-- **`Eₖ(−λx) Pₖ(x)` is an eigenfunction of `∂ₓ` with eigenvalue `λ`** [DSS92, III.2.4, p. 327]:
for `Pₖ` homogeneous monogenic of degree `k`, `n + 2k ≥ 1` and real `λ ≠ 0`,
`∂ₓ [Eₖ(−λx) Pₖ(x)] = λ Eₖ(−λx) Pₖ(x)` at every point of `ℝⁿ`, from
`(∂ₓ + 1) Eₖ(x) Pₖ(x) = 0` (`smoothCKSpatialDirac_axialExponential`). -/
theorem smoothDirac_axialEigenfunction {k : ℕ} (hnk : 1 ≤ n + 2 * k) {lam : ℝ} (hlam : lam ≠ 0)
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic P) (y : EuclideanPoint n) :
    smoothDirac (axialEigenfunction n k lam (cliffordPolynomialRealize n P)) y =
      lam • axialEigenfunction n k lam (cliffordPolynomialRealize n P) y := by
  set c : ℝ := -lam with hcdef
  have hc : c ≠ 0 := neg_ne_zero.2 hlam
  set P' : CliffordPolynomial n := (c⁻¹ ^ k) • P
  have hP' : P' ∈ homogeneousCliffordSubmodule n k := Submodule.smul_of_tower_mem _ _ hP
  have hmono' : PolynomialMonogenic P' := by
    change polynomialDirac P' = 0
    rw [← polynomialDiracLinearMap_apply, map_smul, polynomialDiracLinearMap_apply, hmono,
      smul_zero]
  have hQ : (fun x => cliffordPolynomialRealize n P (c⁻¹ • x)) = cliffordPolynomialRealize n P' :=
    funext fun x => by
      rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, map_smul]
      rfl
  have hF : axialEigenfunction n k lam (cliffordPolynomialRealize n P) =
      fun y => axialExponential n k (cliffordPolynomialRealize n P') (0, 0 + c • y) := by
    funext y
    rw [axialEigenfunction, zero_add, ← hQ]
  have hG := smoothCKDirac_axialExponential hnk hP' hmono'
  have hdiff : DifferentiableAt ℝ
      (cliffordCoordinates fun x => axialExponential n k (cliffordPolynomialRealize n P') (0, x))
      (0 + c • y) := by
    have h1 : ContDiff ℝ ∞ (ckCoordinates (axialExponential n k (cliffordPolynomialRealize n P')))
      := hG.1
    have h2 := (h1.differentiable (by simp)).comp
      (differentiable_const (0 : ℝ) |>.prodMk differentiable_id)
    exact h2 _
  rw [hF, smoothDirac_comp_affine_apply 0 c hdiff]
  have hsp := smoothCKSpatialDirac_axialExponential hnk hP' hmono' (0, 0 + c • y)
  change c • smoothCKSpatialDirac _ (0, 0 + c • y) = _
  rw [hsp, smul_neg, ← neg_smul, hcdef, neg_neg]

end Eigen

end CliffordAnalysis
