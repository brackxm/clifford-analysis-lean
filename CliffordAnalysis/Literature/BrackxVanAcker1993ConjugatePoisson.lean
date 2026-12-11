/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.ConjugatePoissonGegenbauer

/-!
# [BVA93]: A conjugate Poisson kernel in Euclidean space

F. Brackx and N. Van Acker, "A conjugate Poisson kernel in Euclidean space," *Simon Stevin* 67,
3–14, 1993.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The paper numbers its sections, not its results; each declaration is
named by its section.  The setting: in the plane `x, y ∈ ℂ`, `P(x, y) = (1/2π)(1 − |x|²)/|y − x|²`
(`planePoisson`), its conjugate `Q(x, y) = (1/2π)(x ȳ − x̄ y)/|y − x|²` with the imaginary unit
included (`planeConjPoisson`), `E(z) = 1/(2πz)` (`planeCauchyKernel`), `ξ ∧ y = −i(ξ₁y₂ − ξ₂y₁)`
(`planeWedge`); in `ℝᵐ`, `ℝ_m = Cl_{0,m}` (`EuclideanCliffordAlgebra m`), vectors
`x = ∑ eⱼxⱼ` (`CliffordAlgebra.ι`), `x ∧ y = ½(xy − yx)` (`cliffordOuter`), the conjugate Poisson
kernel `Q_m` of §4 (`ballConjPoisson`); `A = 1 − 2rt + r²` (`conjPoissonA`) and the primitive
`I_m = F_m` of §6 vanishing at `r = 0` (`conjPoissonPrimitive`).

Where the formal statement departs from the paper:

* in `ℝᵐ` the kernels are those of [BVA89] without the factor `1/ω_{m−1}`:
  `P_m = (1 − |x|²)/|x − y|ᵐ`, `E_m(x) = x̄/|x|ᵐ`,
  `Q_m = m ∫₀¹ (1 − r²s²)/|sx − y|^{m+2} s^{m−2} ds x ∧ y`;
* in the Chebyshev series of §2, `x = rξ` with `0 ≤ r < 1` and `t = ⟨ξ, y⟩ = ξ₁y₁ + ξ₂y₂`; the
  series start at `k = 1` and are written with index `k + 1`;
* in §6 `|t| < 1`, and the derivative `d/dt` in the recurrence is `deriv`; `I₂` and `I₃` are stated
  as primitives (`HasDerivAt`), as the paper's tables give them, not normalized to vanish at `0`;
* in the closed form of §6, `ξ = x/|x|` and `t = ⟨ξ, y⟩ = ⟨x, y⟩/|x|`, `x ≠ 0`;
* in §4 a monogenic function is `SmoothMonogenicOnNhd`, and `m ≥ 2`;
* `C_k^λ` is `gegenbauerPolynomial λ k`; the recursion of §1 is stated with `C_{−2}^{λ+1} =
  C_{−1}^{λ+1} = 0`; the Gegenbauer series of §§1, 4–6 are stated for `x = rξ`, `ξ, y ∈ S^{m−1}`,
  `t = ⟨ξ, y⟩`, the Clifford-valued ones as a convergent real series times `x ∧ y` (or `ξ ∧ y`);
* `Γ` is the library's `Γ = −x∂ − E` (`smoothAngular`), equal to the paper's `−ξ ∧ ∂_ξ` on
  functions homogeneous of degree `0`; `Γ C_k^{(m−2)/2}(t)` is stated at `x ≠ 0` for the function
  `C_k^{(m−2)/2}(⟨x, y⟩/|x|)`, with `ξ = x/|x|`, for `k ≥ 1` (`Γ C_0 = Γ 1 = 0`), and `Γ P_m` is
  stated in its closed form `−m(1 − |x|²)/|y − x|^{m+2} x ∧ y` beside its series;
* in §5, `|sx − y|` with `0 ≤ s ≤ 1`, and the series of `Q_m` for `0 < r < 1`; the case `m = 2`
  is stated as `Q_2 = ∑_k 2rᵏC_k^1(t) x ∧ y = 2/|y − x|² x ∧ y` (the comparison with the plane `Q`
  of §2 identifies `ℝ²` with `ℂ` and is not restated);
* in §6, `F_m` is the library's integral `∫₀ʳ ρ^{m−2}/A^{m/2} dρ` (`conjPoissonPrimitive`), and the
  paper's defining series is stated as the value of that integral;
* not stated: the Lemma of §4 ([BDS82, 8.6], which the paper cites, its
  integrand not legible on the scan), the MAPLE programs of §7, and the
  relations of §8 involving `R_m`, whose formula the scan does not show legibly.

Each declaration's docstring gives the page. This file is [BVA93]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Polynomial.Chebyshev

open ClassicalAnalysis

namespace CliffordAnalysis.BVA93

/-- **[BVA93, §1], p. 3**: `P_m(x, y) = ∑_k (2k + m − 2)/(m − 2) C_k^{(m−2)/2}(t) rᵏ`, `x = rξ`,
`0 ≤ r < 1`, `m > 2`. -/
theorem section_1 {m : ℕ} (hm : 3 ≤ m) {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m - 2) / (m - 2) *
        (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval (∑ i, ξ i * y i) * r ^ k)
      ((1 - euclideanNormSq (r • ξ)) / euclideanNorm (r • ξ - y) ^ m) :=
  hasSum_poisson_gegenbauer_ball hm hξ hy hr0 hr

/-- **[BVA93, §1], p. 4**: the recursion `(λ + n) C_n^λ(t) = λ[C_n^{λ+1}(t) − C_{n−2}^{λ+1}(t)]`. -/
theorem section_1_recursion (lam t : ℝ) (n : ℕ) :
    ((n : ℝ) + lam) * (gegenbauerPolynomial lam n).eval t =
      lam * ((gegenbauerPolynomial (lam + 1) n).eval t -
        if 2 ≤ n then (gegenbauerPolynomial (lam + 1) (n - 2)).eval t else 0) :=
  add_mul_gegenbauerPolynomial_eval lam t n

/-- **[BVA93, §2], p. 4**: `P(x, y) = (1/2π)(1 + ∑_{k≥1} 2 T_k(t) rᵏ)`, `0 ≤ r < 1`. -/
theorem section_2_chebyshev_poisson {ξ y : ℂ} (hξ : ‖ξ‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => 1 / (2 * Real.pi) *
      (2 * (T ℝ ((k : ℤ) + 1)).eval (ξ.re * y.re + ξ.im * y.im) * r ^ (k + 1)))
      (planePoisson (r * ξ) y - 1 / (2 * Real.pi)) :=
  hasSum_planePoisson hξ hy hr0 hr

/-- **[BVA93, §2], p. 4**: `Q(x, y) = (1/2π)(x ȳ − x̄ y)/|y − x|² = (1/2π) 2 x ∧ y/|y − x|²`. -/
theorem section_2_conj_poisson (x y : ℂ) :
    planeConjPoisson x y = 2 * planeWedge x y / ((2 * Real.pi * ‖y - x‖ ^ 2 : ℝ) : ℂ) := by
  rw [planeConjPoisson, mul_conj_sub_conj_mul_eq_planeWedge]

/-- **[BVA93, §2], p. 4**: `Q(x, y) = (1/2π) ∑_{k≥1} 2 U_{k−1}(t) rᵏ ξ ∧ y`, `0 ≤ r < 1`. -/
theorem section_2_chebyshev_conj_poisson {ξ y : ℂ} (hξ : ‖ξ‖ = 1) (hy : ‖y‖ = 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => ((1 / (2 * Real.pi) *
      (2 * (U ℝ k).eval (ξ.re * y.re + ξ.im * y.im) * r ^ (k + 1)) : ℝ) : ℂ) * planeWedge ξ y)
      (planeConjPoisson (r * ξ) y) :=
  hasSum_planeConjPoisson hξ hy hr0 hr

/-- **[BVA93, §2], p. 5**: `f(x, y) = P(x, y) + Q(x, y) = (1/2π)(y + x)/(y − x)`, `y ∈ S¹`. -/
theorem section_2_holomorphic {x y : ℂ} (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    (planePoisson x y : ℂ) + planeConjPoisson x y = 1 / (2 * Real.pi) * ((y + x) / (y - x)) :=
  planePoisson_add_planeConjPoisson hy hxy

/-- **[BVA93, §2], p. 5**: `P(x, y) + Q(x, y) + 1/2π = 2 E(y − x) y`. -/
theorem section_2_cauchy {x y : ℂ} (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    (planePoisson x y : ℂ) + planeConjPoisson x y + 1 / (2 * Real.pi) =
      2 * planeCauchyKernel (y - x) * y :=
  planePoisson_add_planeConjPoisson_add hy hxy

/-- **[BVA93, §2], p. 5**: `P(x, y) = E(y − x) y − E(y − x*) y`, `x* = x/|x|²`. -/
theorem section_2_inner_outer {x y : ℂ} (hy : ‖y‖ = 1) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    (planePoisson x y : ℂ) =
      planeCauchyKernel (y - x) * y - planeCauchyKernel (y - (‖x‖ ^ 2 : ℝ)⁻¹ • x) * y :=
  planePoisson_eq_sub hy hx0 hx

/-- **[BVA93, §3], p. 6**: for a vector `x` and a bivector `B`, `x B = x · B + x ∧ B`, with
`x · B = ½(xB − Bx)` and `x ∧ B = ½(xB + Bx)`; for two vectors, `xy = x · y + x ∧ y`. -/
theorem section_3 {m : ℕ} (x : Fin m → ℝ) (B : EuclideanCliffordAlgebra m) :
    vectorInner x B + vectorOuter x B = CliffordAlgebra.ι (euclideanQuadraticForm m) x * B :=
  vectorInner_add_vectorOuter x B

/-- **[BVA93, §4], p. 8**: the conjugate Poisson kernel `Q_m(x, y)` is bivector valued. -/
theorem section_4 {m : ℕ} (x y : EuclideanPoint m) :
    ballConjPoisson x y ∈ euclideanGrade m 2 :=
  ballConjPoisson_mem_euclideanGrade x y

/-- **[BVA93, §4], p. 8**: `Q_m` is a conjugate Poisson kernel: for `y ∈ S^{m−1}`, the function
`x ↦ P_m(x, y) + Q_m(x, y)` is monogenic in the unit ball `B_m`. -/
theorem section_4_monogenic {m : ℕ} (hm : 2 ≤ m) {y : EuclideanPoint m}
    (hy : euclideanNormSq y = 1) :
    SmoothMonogenicOnNhd
      (fun x => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (x - y) ^ m) + ballConjPoisson x y)
      {x | euclideanNormSq x < 1} :=
  smoothMonogenicOnNhd_poisson_add_ballConjPoisson hm hy

/-- **[BVA93, §4], p. 8**: `Γ C_k^{(m−2)/2}(t) = −(m − 2) C_{k−1}^{m/2}(t) ξ ∧ y`, `k ≥ 1`, for
`C_k^{(m−2)/2}(⟨x, y⟩/|x|)` at `x ≠ 0`, `ξ = x/|x|`. -/
theorem section_4_gamma {m : ℕ} {x : EuclideanPoint m} (hx : x ≠ 0) (y : EuclideanPoint m) (k : ℕ) :
    smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)).eval
          ((∑ i, z i * y i) / euclideanNorm z))) x =
      -(((m : ℝ) - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
        ((∑ i, x i * y i) / euclideanNorm x)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x))
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y) :=
  smoothAngular_gegenbauer_inner hx y k

/-- **[BVA93, §4], p. 8**: `Γ P_m(x, y) = −m(1 − |x|²)/|y − x|^{m+2} x ∧ y`, `|y| = 1`, `x ≠ y`. -/
theorem section_4_gamma_poisson {m : ℕ} {x y : EuclideanPoint m} (hy : euclideanNormSq y = 1)
    (hxy : x ≠ y) :
    smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) x =
      -((m : ℝ) * (1 - euclideanNormSq x) / euclideanNorm (y - x) ^ (m + 2)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) x)
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y) :=
  smoothAngular_poisson hy hxy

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
          (CliffordAlgebra.ι (euclideanQuadraticForm m) y) :=
  hasSum_smoothAngular_poisson hξ hy hr0 hr

/-- **[BVA93, §5], p. 9**: `1/|sx − y|^{m+2} = ∑_k C_k^{(m+2)/2}(t) rᵏsᵏ`, `x = rξ`, `0 ≤ r < 1`,
`0 ≤ s ≤ 1`. -/
theorem section_5_expansion {m : ℕ} {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r s : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hs0 : 0 ≤ s)
    (hs : s ≤ 1) :
    HasSum (fun k => (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval (∑ i, ξ i * y i) *
        r ^ k * s ^ k)
      (1 / euclideanNorm (s • (r • ξ) - y) ^ (m + 2)) :=
  hasSum_inv_norm_smul_sub_gegenbauer hξ hy hr0 hr hs0 hs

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
        (CliffordAlgebra.ι (euclideanQuadraticForm m) y) :=
  hasSum_ballConjPoisson_gegenbauer hm hξ hy hr0 hr

/-- **[BVA93, §5], p. 9**: for `m = 2`, `Q_2(x, y) = (1/2π) ∑_k 2rᵏ C_k^1(t) x ∧ y
= (1/2π) 2/|y − x|² x ∧ y`, `x = rξ`, `0 < r < 1`. -/
theorem section_5_two {ξ y : EuclideanPoint 2} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => 2 * r ^ k * (gegenbauerPolynomial 1 k).eval (∑ i, ξ i * y i))
      (2 / euclideanNorm (y - r • ξ) ^ 2) ∧
    ballConjPoisson (r • ξ) y = (2 / euclideanNorm (y - r • ξ) ^ 2) •
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm 2) (r • ξ))
        (CliffordAlgebra.ι (euclideanQuadraticForm 2) y) :=
  hasSum_ballConjPoisson_two hξ hy hr0 hr

/-- **[BVA93, §6], p. 9**: `∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t) = 2/A^{m/2} −
(m − 2)F_m(r, t)/r^{m−1}`, `m ≥ 2`, `0 < r < 1`, `|t| ≤ 1`. -/
theorem section_6_series {m : ℕ} (hm : 2 ≤ m) {t r : ℝ} (ht : |t| ≤ 1) (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m) / (k + m - 1) * r ^ k *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t)
      (2 / conjPoissonA r t ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r t) :=
  hasSum_conjPoisson_gegenbauer hm ht hr0 hr

/-- **[BVA93, §6], p. 9**: `F_m(r, t) = ∑_k r^{k+m−1}/(k + m − 1) C_k^{m/2}(t)`, `m ≥ 2`,
`0 ≤ r < 1`, `|t| ≤ 1`. -/
theorem section_6_primitive {m : ℕ} (hm : 2 ≤ m) {t r : ℝ} (ht : |t| ≤ 1) (hr0 : 0 ≤ r)
    (hr : r < 1) :
    HasSum (fun k : ℕ => r ^ (k + m - 1) / (k + m - 1 : ℕ) *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t)
      (conjPoissonPrimitive m r t) :=
  hasSum_conjPoissonPrimitive_gegenbauer hm ht hr0 hr

/-- **[BVA93, §6], p. 9**: `F_m(0, t) = 0`. -/
theorem section_6_zero (m : ℕ) (t : ℝ) : conjPoissonPrimitive m 0 t = 0 :=
  conjPoissonPrimitive_zero m t

/-- **[BVA93, §6], p. 9**: `∂F_m/∂r = r^{m−2}/A^{m/2}`. -/
theorem section_6_deriv {t : ℝ} (ht : |t| < 1) (m : ℕ) (r : ℝ) :
    HasDerivAt (fun r => conjPoissonPrimitive m r t)
      (r ^ (m - 2) / conjPoissonA r t ^ ((m : ℝ) / 2)) r :=
  hasDerivAt_conjPoissonPrimitive_right ht m r

/-- **[BVA93, §6], p. 10**: the recurrence
`I_{m+2} = (1/m)(m − 1 + t d/dt) I_m − (1/m) r^{m−1}/A^{m/2}`. -/
theorem section_6_recurrence {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    conjPoissonPrimitive (m + 2) r t =
      1 / m * ((m - 1) * conjPoissonPrimitive m r t +
        t * deriv (fun s => conjPoissonPrimitive m r s) t) -
      1 / m * (r ^ (m - 1) / conjPoissonA r t ^ ((m : ℝ) / 2)) :=
  conjPoissonPrimitive_add_two hm ht r

/-- **[BVA93, §6], p. 10**: `I₂ = (1/√(1 − t²)) arctan((r − t)/√(1 − t²))`. -/
theorem section_6_two {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    HasDerivAt (fun r => 1 / √(1 - t ^ 2) * Real.arctan ((r - t) / √(1 - t ^ 2)))
      (1 / conjPoissonA r t) r :=
  hasDerivAt_conjPoissonPrimitive_two ht r

/-- **[BVA93, §6], p. 10**: `I₃ = (rt − 1)/((1 − t²)√(1 − 2rt + r²))`. -/
theorem section_6_three {t : ℝ} (ht : |t| < 1) (r : ℝ) :
    HasDerivAt (fun r => (r * t - 1) / ((1 - t ^ 2) * √(conjPoissonA r t)))
      (r / conjPoissonA r t ^ ((3 : ℝ) / 2)) r :=
  hasDerivAt_conjPoissonPrimitive_three ht r

/-- **[BVA93, §6], p. 10**: the conjugate Poisson kernel in closed form,
`Q_m(x, y) = [2/|y − x|ᵐ − ((m − 2)/|x|^{m−1}) F_m(|x|, ⟨ξ, y⟩)] x ∧ y`. -/
theorem section_6_closed_form {m : ℕ} (hm : 2 ≤ m) {x y : EuclideanPoint m} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x < 1) (hy : euclideanNormSq y = 1) :
    ballConjPoisson x y =
      (2 / euclideanNorm (y - x) ^ m - ((m : ℝ) - 2) / euclideanNorm x ^ (m - 1) *
        conjPoissonPrimitive m (euclideanNorm x) ((∑ i, x i * y i) / euclideanNorm x)) •
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm m) x)
        (CliffordAlgebra.ι (euclideanQuadraticForm m) y) :=
  ballConjPoisson_eq hm hx hx1 hy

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
              CliffordAlgebra.ι (euclideanQuadraticForm m) y)) :=
  algebraMap_poisson_eq_sub hx hx1.ne hy

end CliffordAnalysis.BVA93
