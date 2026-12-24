/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.ConjugatePoissonGegenbauer

/-!
# The comparator challenge: [BVA93]

Generated from `CliffordAnalysis/Literature/BrackxVanAcker1993ConjugatePoisson.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ComplexConjugate Polynomial.Chebyshev

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BVA93

/-- **[BVA93, §1], p. 3**: `P_m(x, y) = ∑_k (2k + m − 2)/(m − 2) C_k^{(m−2)/2}(t) rᵏ`, `x = rξ`,
`0 ≤ r < 1`, `m > 2`. -/
theorem section_1 {m : ℕ} (hm : 3 ≤ m) {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m - 2) / (m - 2) *
        (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval (∑ i, ξ i * y i) * r ^ k)
      ((1 - euclideanNormSq (r • ξ)) / euclideanNorm (r • ξ - y) ^ m) := sorry

/-- **[BVA93, §1], p. 4**: the recursion `(λ + n) C_n^λ(t) = λ[C_n^{λ+1}(t) − C_{n−2}^{λ+1}(t)]`. -/
theorem section_1_recursion (lam t : ℝ) (n : ℕ) :
    ((n : ℝ) + lam) * (gegenbauerPolynomial lam n).eval t =
      lam * ((gegenbauerPolynomial (lam + 1) n).eval t -
        if 2 ≤ n then (gegenbauerPolynomial (lam + 1) (n - 2)).eval t else 0) := sorry

/-- **[BVA93, §2], p. 4**: `P(x, y) = (1/2π)(1 + ∑_{k≥1} 2 T_k(t) rᵏ)`, `0 ≤ r < 1`. -/
theorem section_2_chebyshev_poisson {ξ y : ℂ} (hξ : ‖ξ‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => 1 / (2 * Real.pi) *
      (2 * (T ℝ ((k : ℤ) + 1)).eval (ξ.re * y.re + ξ.im * y.im) * r ^ (k + 1)))
      (planePoisson (r * ξ) y - 1 / (2 * Real.pi)) := sorry

/-- **[BVA93, §2], p. 4**: `Q(x, y) = (1/2π)(x ȳ − x̄ y)/|y − x|² = (1/2π) 2 x ∧ y/|y − x|²`. -/
theorem section_2_conj_poisson (x y : ℂ) :
    planeConjPoisson x y = 2 * planeWedge x y / ((2 * Real.pi * ‖y - x‖ ^ 2 : ℝ) : ℂ) := sorry

/-- **[BVA93, §2], p. 4**: `Q(x, y) = (1/2π) ∑_{k≥1} 2 U_{k−1}(t) rᵏ ξ ∧ y`, `0 ≤ r < 1`. -/
theorem section_2_chebyshev_conj_poisson {ξ y : ℂ} (hξ : ‖ξ‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => ((1 / (2 * Real.pi) *
      (2 * (U ℝ k).eval (ξ.re * y.re + ξ.im * y.im) * r ^ (k + 1)) : ℝ) : ℂ) * planeWedge ξ y)
      (planeConjPoisson (r * ξ) y) := sorry

/-- **[BVA93, §2], p. 5**: `f(x, y) = P(x, y) + Q(x, y) = (1/2π)(y + x)/(y − x)`, `y ∈ S¹`. -/
theorem section_2_holomorphic {x y : ℂ} (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    (planePoisson x y : ℂ) + planeConjPoisson x y = 1 / (2 * Real.pi) * ((y + x) / (y - x)) := sorry

/-- **[BVA93, §2], p. 5**: `P(x, y) + Q(x, y) + 1/2π = 2 E(y − x) y`. -/
theorem section_2_cauchy {x y : ℂ} (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    (planePoisson x y : ℂ) + planeConjPoisson x y + 1 / (2 * Real.pi) =
      2 * planeCauchyKernel (y - x) * y := sorry

/-- **[BVA93, §2], p. 5**: `P(x, y) = E(y − x) y − E(y − x*) y`, `x* = x/|x|²`. -/
theorem section_2_inner_outer {x y : ℂ} (hy : ‖y‖ = 1) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    (planePoisson x y : ℂ) =
      planeCauchyKernel (y - x) * y - planeCauchyKernel (y - (‖x‖ ^ 2 : ℝ)⁻¹ • x) * y := sorry

/-- **[BVA93, §3], p. 6**: for a vector `x` and a bivector `B`, `x B = x · B + x ∧ B`, with
`x · B = ½(xB − Bx)` and `x ∧ B = ½(xB + Bx)`; for two vectors, `xy = x · y + x ∧ y`. -/
theorem section_3 {m : ℕ} (x : Fin m → ℝ) (B : EuclideanCliffordAlgebra m) :
    vectorInner x B + vectorOuter x B = CliffordAlgebra.ι (euclideanQuadraticForm m) x * B := sorry

/-- **[BVA93, §4], p. 8**: the conjugate Poisson kernel `Q_m(x, y)` is bivector valued. -/
theorem section_4 {m : ℕ} (x y : EuclideanPoint m) :
    ballConjPoisson x y ∈ euclideanGrade m 2 := sorry

/-- **[BVA93, §4], p. 8**: `Q_m` is a conjugate Poisson kernel: for `y ∈ S^{m−1}`, the function
`x ↦ P_m(x, y) + Q_m(x, y)` is monogenic in the unit ball `B_m`. -/
theorem section_4_monogenic {m : ℕ} (hm : 2 ≤ m) {y : EuclideanPoint m}
    (hy : euclideanNormSq y = 1) :
    SmoothMonogenicOnNhd
      (fun x => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (x - y) ^ m) + ballConjPoisson x y)
      {x | euclideanNormSq x < 1} := sorry

/-- **[BVA93, §4], p. 8**: `Γ C_k^{(m−2)/2}(t) = −(m − 2) C_{k−1}^{m/2}(t) ξ ∧ y`, `k ≥ 1`, for
`C_k^{(m−2)/2}(⟨x, y⟩/|x|)` at `x ≠ 0`, `ξ = x/|x|`. -/
theorem section_4_gamma {m : ℕ} {x : EuclideanPoint m} (hx : x ≠ 0) (y : EuclideanPoint m) (k : ℕ) :
    smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)).eval
          ((∑ i, z i * y i) / euclideanNorm z))) x =
      -(((m : ℝ) - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
        ((∑ i, x i * y i) / euclideanNorm x)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x))
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y) := sorry

/-- **[BVA93, §4], p. 8**: `Γ P_m(x, y) = −m(1 − |x|²)/|y − x|^{m+2} x ∧ y`, `|y| = 1`, `x ≠ y`. -/
theorem section_4_gamma_poisson {m : ℕ} {x y : EuclideanPoint m} (hy : euclideanNormSq y = 1)
    (hxy : x ≠ y) :
    smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) x =
      -((m : ℝ) * (1 - euclideanNormSq x) / euclideanNorm (y - x) ^ (m + 2)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) x)
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y) := sorry

/-- **[BVA93, §4], p. 8**: `Γ P_m(x, y) = −∑_{k≥1} (2k + m − 2) C_{k−1}^{m/2}(t) rᵏ ξ ∧ y
= −∑_{ℓ≥0} (2ℓ + m) C_ℓ^{m/2}(t) r^ℓ x ∧ y = −m(1 − |x|²)/|y − x|^{m+2} x ∧ y`, `x = rξ`,
`0 ≤ r < 1`, the real series converging to `rc` and `c = m(1 − r²)/A^{m/2+1}`. -/
theorem section_4_gamma_poisson_series {m : ℕ} {ξ y : EuclideanPoint m}
    (hξ : euclideanNormSq ξ = 1) (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
        (∑ i, ξ i * y i) * r ^ k)
      ((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1)) ∧
    HasSum (fun k : ℕ => (2 * (k + 1 : ℕ) + m - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
        (∑ i, ξ i * y i) * r ^ (k + 1))
      (r * ((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1))) ∧
    smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) (r • ξ) =
      -((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) (r • ξ))
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y) ∧
    smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) (r • ξ) =
      -(r * ((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1))) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) ξ)
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y) := sorry

/-- **[BVA93, §5], p. 9**: `1/|sx − y|^{m+2} = ∑_k C_k^{(m+2)/2}(t) rᵏsᵏ`, `x = rξ`, `0 ≤ r < 1`,
`0 ≤ s ≤ 1`. -/
theorem section_5_expansion {m : ℕ} {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r s : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hs0 : 0 ≤ s)
    (hs : s ≤ 1) :
    HasSum (fun k => (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval (∑ i, ξ i * y i) *
        r ^ k * s ^ k)
      (1 / euclideanNorm (s • (r • ξ) - y) ^ (m + 2)) := sorry

/-- **[BVA93, §5], p. 9**: `Q_m(x, y) = (m/ω) ∑_k C_k^{(m+2)/2}(t) rᵏ[1/(k + m − 1) − r²/(k + m + 1)]
x ∧ y = (1/ω)[∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t)] x ∧ y`, `x = rξ`, `0 < r < 1`, `m ≥ 2`
(the kernels without `1/ω_{m−1}`), the two real series converging to the same value. -/
theorem section_5 {m : ℕ} (hm : 2 ≤ m) {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => m * (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval (∑ i, ξ i * y i) *
        r ^ k * (1 / (k + m - 1) - r ^ 2 / (k + m + 1)))
      (2 / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r (∑ i, ξ i * y i)) ∧
    HasSum (fun k : ℕ => (2 * k + m) / (k + m - 1) * r ^ k *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval (∑ i, ξ i * y i))
      (2 / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r (∑ i, ξ i * y i)) ∧
    ballConjPoisson (r • ξ) y = (2 / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r (∑ i, ξ i * y i)) •
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) (r • ξ))
        (CliffordAlgebra.ι (euclideanQuadraticForm m) y) := sorry

/-- **[BVA93, §5], p. 9**: for `m = 2`, `Q_2(x, y) = (1/2π) ∑_k 2rᵏ C_k^1(t) x ∧ y
= (1/2π) 2/|y − x|² x ∧ y`, `x = rξ`, `0 < r < 1`. -/
theorem section_5_two {ξ y : EuclideanPoint 2} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => 2 * r ^ k * (gegenbauerPolynomial 1 k).eval (∑ i, ξ i * y i))
      (2 / euclideanNorm (y - r • ξ) ^ 2) ∧
    ballConjPoisson (r • ξ) y = (2 / euclideanNorm (y - r • ξ) ^ 2) •
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm 2) (r • ξ))
        (CliffordAlgebra.ι (euclideanQuadraticForm 2) y) := sorry

/-- **[BVA93, §6], p. 9**: `∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t) = 2/A^{m/2} −
(m − 2)F_m(r, t)/r^{m−1}`, `m ≥ 2`, `0 < r < 1`, `|t| ≤ 1`. -/
theorem section_6_series {m : ℕ} (hm : 2 ≤ m) {t r : ℝ} (ht : |t| ≤ 1) (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m) / (k + m - 1) * r ^ k *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t)
      (2 / conjPoissonA r t ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r t) := sorry

/-- **[BVA93, §6], p. 9**: `F_m(r, t) = ∑_k r^{k+m−1}/(k + m − 1) C_k^{m/2}(t)`, `m ≥ 2`,
`0 ≤ r < 1`, `|t| ≤ 1`. -/
theorem section_6_primitive {m : ℕ} (hm : 2 ≤ m) {t r : ℝ} (ht : |t| ≤ 1) (hr0 : 0 ≤ r)
    (hr : r < 1) :
    HasSum (fun k : ℕ => r ^ (k + m - 1) / (k + m - 1 : ℕ) *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t)
      (conjPoissonPrimitive m r t) := sorry

/-- **[BVA93, §6], p. 9**: `F_m(0, t) = 0`. -/
theorem section_6_zero (m : ℕ) (t : ℝ) : conjPoissonPrimitive m 0 t = 0 := sorry

/-- **[BVA93, §6], p. 9**: `∂F_m/∂r = r^{m−2}/A^{m/2}`. -/
theorem section_6_deriv {t : ℝ} (ht : |t| < 1) (m : ℕ) (r : ℝ) :
    HasDerivAt (fun r => conjPoissonPrimitive m r t)
      (r ^ (m - 2) / conjPoissonA r t ^ ((m : ℝ) / 2)) r := sorry

/-- **[BVA93, §6], p. 10**: the recurrence
`I_{m+2} = (1/m)(m − 1 + t d/dt) I_m − (1/m) r^{m−1}/A^{m/2}`. -/
theorem section_6_recurrence {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    conjPoissonPrimitive (m + 2) r t =
      1 / m * ((m - 1) * conjPoissonPrimitive m r t +
        t * deriv (fun s => conjPoissonPrimitive m r s) t) -
      1 / m * (r ^ (m - 1) / conjPoissonA r t ^ ((m : ℝ) / 2)) := sorry

/-- **[BVA93, §6], p. 10**: `I₂ = (1/√(1 − t²)) arctan((r − t)/√(1 − t²))`. -/
theorem section_6_two {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    HasDerivAt (fun r => 1 / √(1 - t ^ 2) * Real.arctan ((r - t) / √(1 - t ^ 2)))
      (1 / conjPoissonA r t) r := sorry

/-- **[BVA93, §6], p. 10**: `I₃ = (rt − 1)/((1 − t²)√(1 − 2rt + r²))`. -/
theorem section_6_three {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    HasDerivAt (fun r => (r * t - 1) / ((1 - t ^ 2) * √(conjPoissonA r t)))
      (r / conjPoissonA r t ^ ((3 : ℝ) / 2)) r := sorry

/-- **[BVA93, §6], p. 10**: the conjugate Poisson kernel in closed form,
`Q_m(x, y) = [2/|y − x|ᵐ − ((m − 2)/|x|^{m−1}) F_m(|x|, ⟨ξ, y⟩)] x ∧ y`. -/
theorem section_6_closed_form {m : ℕ} (hm : 2 ≤ m) {x y : EuclideanPoint m} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x < 1) (hy : euclideanNormSq y = 1) :
    ballConjPoisson x y =
      (2 / euclideanNorm (y - x) ^ m - ((m : ℝ) - 2) / euclideanNorm x ^ (m - 1) *
        conjPoissonPrimitive m (euclideanNorm x) ((∑ i, x i * y i) / euclideanNorm x)) •
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) x)
        (CliffordAlgebra.ι (euclideanQuadraticForm m) y) := sorry

/-- **[BVA93, §8], p. 13**: `P_m(x, y) = E_m(y − x) y − (1/|x|^{m−2}) E_m(y − x*) y`. -/
theorem section_8 {m : ℕ} {x y : EuclideanPoint m} (hx : x ≠ 0) (hx1 : euclideanNormSq x < 1)
    (hy : euclideanNormSq y = 1) :
    algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (x - y) ^ m) =
      (euclideanNorm (y - x) ^ m)⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) (x - y) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) y) -
        (euclideanNormSq x / euclideanNorm x ^ m) •
          ((euclideanNorm (y - (euclideanNormSq x)⁻¹ • x) ^ m)⁻¹ •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNormSq x)⁻¹ • x - y) *
              CliffordAlgebra.ι (euclideanQuadraticForm m) y)) := sorry

end CliffordAnalysis.Comparator.BVA93
