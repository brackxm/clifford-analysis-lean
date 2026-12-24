/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.SphericalHarmonics.SolidZonalKernel
public import ClassicalAnalysis.SphericalHarmonics.ZonalDoubleLaplacianExplicit
public import CliffordAnalysis.GeneralizedPower.FueterSceQianKelvin
public import CliffordAnalysis.GeneralizedPower.LaplacianVectorCommutator
public import CliffordAnalysis.GeneralizedPower.ZonalFueter

/-!
# The comparator challenge: [ADW21]

Generated from `CliffordAnalysis/Literature/AltavillaEtAl2021ZonalFueter.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter Topology Laplacian InnerProductSpace Polynomial Finset Set Complex ComplexConjugate

open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.ADW21

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ℝₙ" => EuclideanCliffordAlgebra n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The explicit sum (1.6)** [ADW21, (1.6), p. 6]: for `λ > −1/2`,
`C_k^λ(z) = ∑_{j ≤ k/2} (−1)^j Γ(k − j + λ)/(Γ(λ) j! (k − 2j)!) (2z)^{k−2j}`; at `λ = 0` the
degree `k = 0` is excluded (Mathlib's `Γ(0) = 0`). -/
theorem equation_1_6 {μ : ℝ} (hμ : -1 / 2 < μ) {k : ℕ} (hμk : μ ≠ 0 ∨ k ≠ 0) (z : ℝ) :
    (gegenbauerPolynomial μ k).eval z =
      ∑ j ∈ range (k / 2 + 1), (-1) ^ j * Real.Gamma ((k - j : ℕ) + μ) /
        (Real.Gamma μ * (j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) *
          (2 * z) ^ (k - 2 * j) := sorry

/-- **The recurrence (1.8)** [ADW21, (1.8), p. 6], with `k + 2` for `k`, multiplied out:
`2(k + 2 + λ) z C_{k+1}^{λ+1} = (k + 2) C_{k+2}^{λ+1} + (k + 2 + 2λ) C_k^{λ+1}`. -/
theorem equation_1_8_a (μ : ℝ) (k : ℕ) :
    C (2 * ((k : ℝ) + 2 + μ)) * X * gegenbauerPolynomial (μ + 1) (k + 1) =
      C ((k : ℝ) + 2) * gegenbauerPolynomial (μ + 1) (k + 2) +
        C ((k : ℝ) + 2 + 2 * μ) * gegenbauerPolynomial (μ + 1) k := sorry

/-- **The recurrence (1.8)** [ADW21, (1.8), p. 6] as printed, for `λ > −1/2` and `k ≥ 2`
(written `k + 2`): `z C_{k−1}^{λ+1}(z) = k/(2(k + λ)) C_k^{λ+1}(z) + (k + 2λ)/(2(k + λ))
C_{k−2}^{λ+1}(z)`. -/
theorem equation_1_8_b {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) (z : ℝ) :
    z * (gegenbauerPolynomial (μ + 1) (k + 1)).eval z =
      ((k : ℝ) + 2) / (2 * ((k : ℝ) + 2 + μ)) * (gegenbauerPolynomial (μ + 1) (k + 2)).eval z +
        ((k : ℝ) + 2 + 2 * μ) / (2 * ((k : ℝ) + 2 + μ)) *
          (gegenbauerPolynomial (μ + 1) k).eval z := sorry

/-- **(1.9)** [ADW21, (1.9), p. 6]: `4λ(ℓ + λ + 1)(1 − t²) C_ℓ^{λ+1}(t)
= (ℓ + 2λ)(ℓ + 2λ + 1) C_ℓ^λ(t) − (ℓ + 1)(ℓ + 2) C_{ℓ+2}^λ(t)`, every real `λ`. -/
theorem equation_1_9 (μ : ℝ) (ℓ : ℕ) (t : ℝ) :
    4 * μ * ((ℓ : ℝ) + μ + 1) * (1 - t ^ 2) * (gegenbauerPolynomial (μ + 1) ℓ).eval t =
      ((ℓ : ℝ) + 2 * μ) * ((ℓ : ℝ) + 2 * μ + 1) * (gegenbauerPolynomial μ ℓ).eval t -
        ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * (gegenbauerPolynomial μ (ℓ + 2)).eval t := sorry

/-- **(1.10)** [ADW21, (1.10), p. 6], with `m + 2` for `m`, for `λ ≠ 0`:
`(λ + m + 2)/λ C_{m+2}^λ = C_{m+2}^{λ+1} − C_m^{λ+1}`. -/
theorem equation_1_10_a {μ : ℝ} (hμ : μ ≠ 0) (m : ℕ) :
    C ((μ + ((m + 2 : ℕ) : ℝ)) / μ) * gegenbauerPolynomial μ (m + 2) =
      gegenbauerPolynomial (μ + 1) (m + 2) - gegenbauerPolynomial (μ + 1) m := sorry

/-- **(1.10) for every degree** [ADW21, (1.10), p. 6], `λ ≠ 0`:
`(λ + m)/λ C_m^λ(t) = C_m^{λ+1}(t) − C_{m−2}^{λ+1}(t)`, with `C_{−2} = C_{−1} = 0`. -/
theorem equation_1_10_b {μ : ℝ} (hμ : μ ≠ 0) (m : ℕ) (t : ℝ) :
    (μ + m) / μ * (gegenbauerPolynomial μ m).eval t =
      (gegenbauerPolynomial (μ + 1) m).eval t -
        if 2 ≤ m then (gegenbauerPolynomial (μ + 1) (m - 2)).eval t else 0 := sorry

/-- **(1.11), first form** [ADW21, (1.11), p. 6], with `k + 1` for `k`:
`t (C_{k+1}^λ)′ − (k + 1) C_{k+1}^λ = (C_k^λ)′`, every real `λ`. -/
theorem equation_1_11_a (μ : ℝ) (k : ℕ) :
    X * derivative (gegenbauerPolynomial μ (k + 1)) -
        C ((k : ℝ) + 1) * gegenbauerPolynomial μ (k + 1) =
      derivative (gegenbauerPolynomial μ k) := sorry

/-- **(1.11), second form** [ADW21, (1.11), p. 6], with `k + 2` for `k`:
`2λ t C_{k+1}^{λ+1} − (k + 2) C_{k+2}^λ = 2λ C_k^{λ+1}`, every real `λ`. -/
theorem equation_1_11_b (μ : ℝ) (k : ℕ) :
    C (2 * μ) * X * gegenbauerPolynomial (μ + 1) (k + 1) -
        C ((k : ℝ) + 2) * gegenbauerPolynomial μ (k + 2) =
      C (2 * μ) * gegenbauerPolynomial (μ + 1) k := sorry

/-- **(1.15)** [ADW21, (1.15), p. 6], with `k + 2` for `k`: `2T_{k+2} = C_{k+2}^1 − C_k^1`. -/
theorem equation_1_15_a (k : ℕ) :
    2 * Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
      gegenbauerPolynomial 1 (k + 2) - gegenbauerPolynomial 1 k := sorry

/-- **(1.15) for every `k ≥ 1`** [ADW21, (1.15), p. 6]: `2T_k(t) = C_k^1(t) − C_{k−2}^1(t)`, with
`C_{−1} = 0`. -/
theorem equation_1_15_b {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    2 * (Chebyshev.T ℝ k).eval t =
      (gegenbauerPolynomial 1 k).eval t -
        if 2 ≤ k then (gegenbauerPolynomial 1 (k - 2)).eval t else 0 := sorry

/-- **The limit of (1.14)** [ADW21, (1.14), p. 6] in one variable: for `k ≥ 1`,
`(k + λ)/λ C_k^λ(w) → 2T_k(w)` as `λ → 0`, `λ ≠ 0`. -/
theorem equation_1_14_a {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    Tendsto (fun μ : ℝ => ((k : ℝ) + μ) / μ * (gegenbauerPolynomial μ k).eval w) (𝓝[≠] 0)
      (𝓝 (2 * (Chebyshev.T ℝ k).eval w)) := sorry

/-- **Lemma 3.1** [ADW21, Lemma 3.1, p. 12]: for `λ > 0`,
`C_{k+2m}^λ = ∑_{j=0}^m α_j C_{k+2(m−j)}^{λ+m}` with
`α_m = (−1)^m Γ(λ + m) Γ(λ + k + m + 1)/(Γ(λ) Γ(λ + k + 2m + 1))`. -/
theorem lemma_3_1 {μ : ℝ} (hμ : 0 < μ) (k m : ℕ) :
    ∃ α : ℕ → ℝ, gegenbauerPolynomial μ (k + 2 * m) =
        ∑ j ∈ range (m + 1), C (α j) * gegenbauerPolynomial (μ + m) (k + 2 * (m - j)) ∧
      α m = (-1) ^ m * Real.Gamma (μ + m) * Real.Gamma (μ + k + m + 1) /
        (Real.Gamma μ * Real.Gamma (μ + k + 2 * m + 1)) := sorry

/-- **Corollary 3.2** [ADW21, Corollary 3.2, p. 12]: for `m ≥ 1`,
`2T_{k+2m} = ∑_{j=0}^m α̂_j C_{k+2(m−j)}^m` with `α̂_m = (−1)^m Γ(m) Γ(k + m + 1)/Γ(k + 2m)`. -/
theorem corollary_3_2 (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ α : ℕ → ℝ, 2 * Chebyshev.T ℝ ((k + 2 * m : ℕ) : ℤ) =
        ∑ j ∈ range (m + 1), C (α j) * gegenbauerPolynomial m (k + 2 * (m - j)) ∧
      α m = (-1) ^ m * Real.Gamma m * Real.Gamma (k + m + 1) / Real.Gamma (k + 2 * m) := sorry

/-- **Harmonicity in `x`** [ADW21, proof of Theorem 3.4, p. 13]: in dimension `N = 2ν + 2`,
`x ↦ (|x||y|)ⁿ C_n^ν(w)` is harmonic. -/
theorem theorem_3_4_a [FiniteDimensional ℝ E] {ν : ℝ} (hN : (Module.finrank ℝ E : ℝ) = 2 * ν + 2)
    (n : ℕ) (x y : E) :
    Δ (fun z => solidGegenbauer ν n z y) x = 0 := sorry

/-- **The closed form of `c^N_{j,ℓ,k}`** [ADW21, Lemma 3.3, p. 13], `N > 0`, `j ≤ ℓ`:
`4ʲ ℓ!/(ℓ − j)! Γ(k + ℓ + N/2)/Γ(k + ℓ − j + N/2)`. -/
theorem lemma_3_3_a {N : ℝ} (hN : 0 < N) (k : ℕ) {j ℓ : ℕ} (h : j ≤ ℓ) :
    laplacianNormSqPowCoeff N k j ℓ =
      4 ^ j * (ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ) *
        Real.Gamma (k + ℓ + N / 2) / Real.Gamma (k + ℓ - j + N / 2) := sorry

/-- **Lemma 3.3** [ADW21, Lemma 3.3, p. 13]: for `H` harmonic and homogeneous of degree `k`
(a spherical harmonic of degree `k`), `Δʲ(|x|^{2ℓ} H) = c^N_{j,ℓ,k} |x|^{2ℓ−2j} H`, with
`c^N_{j,ℓ,k} = 0` for `j > ℓ` and `4ʲ ℓ!/(ℓ − j)! Γ(k + ℓ + N/2)/Γ(k + ℓ − j + N/2)` for `j ≤ ℓ`
(`laplacianNormSqPowCoeff_of_lt`, `laplacianNormSqPowCoeff_of_le`). -/
theorem lemma_3_3_b [FiniteDimensional ℝ E] {H : E → ℝ} {k : ℕ} (hH : ContDiff ℝ 2 H)
    (hΔ : ∀ x, Δ H x = 0) (hhom : ∀ (t : ℝ) x, H (t • x) = t ^ k * H x) (j ℓ : ℕ) (x : E) :
    (laplacian^[j] (fun z => (‖z‖ ^ 2) ^ ℓ * H z)) x =
      laplacianNormSqPowCoeff (Module.finrank ℝ E) k j ℓ * ((‖x‖ ^ 2) ^ (ℓ - j) * H x) := sorry

/-- **(1.13) on the sphere** [ADW21, (1.13), p. 6]: for `N ≥ 3` and `λ = (N − 2)/2`, the zonal
harmonic of the normalized inner product is `σ(S^{N−1}) Z_k(ω, η) = (k + λ)/λ C_k^λ(⟨ω, η⟩)`. -/
theorem equation_1_13_a {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (ζ η : unitSphere n) :
    (sphereMeasure n).real Set.univ * zonalKernel n k ζ η =
      ((k : ℝ) + ((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2) *
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
          (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) := sorry

/-- **(1.13) in `ℝᴺ ∖ {0}`** [ADW21, (1.13), p. 6]: for `N ≥ 3`, `λ = (N − 2)/2` and `x, y ≠ 0`,
`Z_k^λ(x, y) = (|x||y|)ᵏ σ(S^{N−1}) Z_k(x/|x|, y/|y|)`. -/
theorem equation_1_13_b {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) (ζ η : unitSphere n)
    (hζ : (ζ : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x)
    (hη : (η : EuclideanSpace ℝ (Fin n)) = ‖y‖⁻¹ • y) :
    solidZonal (((n : ℝ) - 2) / 2) k x y =
      (‖x‖ * ‖y‖) ^ k * ((sphereMeasure n).real Set.univ * zonalKernel n k ζ η) := sorry

/-- **(1.14) on the circle** [ADW21, (1.14), p. 6]: for `k ≥ 1`,
`σ(S¹) Z_k(ω, η) = 2T_k(⟨ω, η⟩)`. -/
theorem equation_1_14_b {k : ℕ} (hk : 1 ≤ k) (ζ η : unitSphere 2) :
    (sphereMeasure 2).real Set.univ * zonalKernel 2 k ζ η =
      2 * (Chebyshev.T ℝ k).eval (inner ℝ (ζ : EuclideanSpace ℝ (Fin 2)) η) := sorry

/-- **The limit (1.14)** [ADW21, (1.14), p. 6]: for `k ≥ 1`,
`Z_k^λ(x, y) = (k + λ)/λ C_k^λ(w)(|x||y|)ᵏ → 2T_k(w)(|x||y|)ᵏ` as `λ → 0`, `λ ≠ 0`. -/
theorem equation_1_14_c {k : ℕ}
    (hk : 1 ≤ k) (x y : E) :
    Tendsto (fun μ : ℝ => solidZonal μ k x y) (𝓝[≠] 0) (𝓝 (2 * solidChebyshev k x y)) := sorry

/-- **The coefficient of Theorem 3.4** [ADW21, Theorem 3.4, p. 13], corrected:
`(−1)^m 4^{2m} Γ(m + 1)² Γ(λ + m)/Γ(λ) Γ(λ + k + 2m + 1)/Γ(λ + k + m + 1)
= α_m^{m,λ} (c^{2(λ+m)+2}_{m,m,k})²`, with `α_m^{m,λ}` of Lemma 3.1 and `c` of Lemma 3.3. -/
theorem theorem_3_4_b {μ : ℝ} (hμ : 0 < μ) (m k : ℕ) :
    (-1) ^ m * 4 ^ (2 * m) * Real.Gamma (m + 1) ^ 2 * Real.Gamma (μ + m) / Real.Gamma μ *
        Real.Gamma (μ + k + 2 * m + 1) / Real.Gamma (μ + k + m + 1) =
      (-1) ^ m * Real.Gamma (μ + m) * Real.Gamma (μ + k + m + 1) /
          (Real.Gamma μ * Real.Gamma (μ + k + 2 * m + 1)) *
        laplacianNormSqPowCoeff (2 * (μ + m) + 2) k m m ^ 2 := sorry

/-- **Theorem 3.4** [ADW21, Theorem 3.4, p. 13], with the corrected coefficient: for `λ > 0`
and `N = 2(λ + m) + 2`,
`(Δ_y Δ_x)^m [(|x||y|)^{k+2m} C_{k+2m}^λ(w)] = β_k^{m,λ} (|x||y|)ᵏ C_k^{λ+m}(w)`,
`β_k^{m,λ} = (−1)^m 4^{2m} Γ(m + 1)² Γ(λ + m)/Γ(λ) Γ(λ + k + 2m + 1)/Γ(λ + k + m + 1)`, for all
`x`, `y`. -/
theorem theorem_3_4_c [FiniteDimensional ℝ E] {μ : ℝ} (hμ : 0 < μ) {m : ℕ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * (μ + m) + 2) (k : ℕ) (x y : E) :
    (laplacianXY^[m] (solidGegenbauer μ (k + 2 * m))) x y =
      (-1) ^ m * 4 ^ (2 * m) * Real.Gamma (m + 1) ^ 2 * Real.Gamma (μ + m) / Real.Gamma μ *
        Real.Gamma (μ + k + 2 * m + 1) / Real.Gamma (μ + k + m + 1) *
          solidGegenbauer (μ + m) k x y := sorry

/-- **The printed coefficient of Theorem 3.4 is wrong** [ADW21, Theorem 3.4, p. 13]: with
`Γ(m − 1)²` in place of `Γ(m + 1)²` the formula fails in dimension `2(λ + m) + 2` for every
`λ > 0`, `m ≥ 1` (at `k = 0`, `x = y = 0`; at `m = 1` the printed `Γ(0)` is a pole, and the
refutation there uses Mathlib's `Γ(0) = 0`). The statement as printed is refuted here. -/
theorem theorem_3_4_printed [FiniteDimensional ℝ E] {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : 1 ≤ m)
    (hN : (Module.finrank ℝ E : ℝ) = 2 * (μ + m) + 2) :
    ¬ ∀ (k : ℕ) (x y : E), (laplacianXY^[m] (solidGegenbauer μ (k + 2 * m))) x y =
      (-1) ^ m * 4 ^ (2 * m) * Real.Gamma ((m : ℝ) - 1) ^ 2 * Real.Gamma (μ + m) /
        Real.Gamma μ * Real.Gamma (μ + k + 2 * m + 1) / Real.Gamma (μ + k + m + 1) *
          solidGegenbauer (μ + m) k x y := sorry

/-- **Corollary 3.5** [ADW21, Corollary 3.5, p. 14], with the corrected coefficient: in
dimension `N = 2m + 3`, `(Δ_y Δ_x)^m Z_{k+2m}^{1/2} = β̃_k^m Z_k^{1/2+m}` with
`β̃_k^m = (−1)^m Γ(m + 1) Γ(2m + 2) Γ(k + m + 1) Γ(2k + 4m + 1) (2k + 4m + 1)²/
((2k + 2m + 1)² Γ(k + 2m + 1) Γ(2k + 2m + 1))`, i.e. `(2k + 4m + 1)(2m + 1)/(2k + 2m + 1)
β_k^{m,1/2}`. -/
theorem corollary_3_5 [FiniteDimensional ℝ E] {m : ℕ} (hN : Module.finrank ℝ E = 2 * m + 3)
    (k : ℕ) (x y : E) :
    (laplacianXY^[m] (solidZonal (1 / 2) (k + 2 * m))) x y =
      (-1) ^ m * Real.Gamma (m + 1) * Real.Gamma (2 * m + 2) * Real.Gamma (k + m + 1) *
          Real.Gamma (2 * k + 4 * m + 1) * (2 * k + 4 * m + 1) ^ 2 /
        ((2 * k + 2 * m + 1) ^ 2 * Real.Gamma (k + 2 * m + 1) * Real.Gamma (2 * k + 2 * m + 1)) *
        solidZonal (1 / 2 + m) k x y := sorry

/-- **The printed coefficient of Corollary 3.5 is wrong** [ADW21, Corollary 3.5, p. 14]: the
printed `β̃_k^m = (−1)^m Γ(m + 1)Γ(2m + 2)Γ(k + m + 1)Γ(2k + 4m + 1)/(2(k + 2m)(2k + 2m + 1)²
Γ(k + 2m + 1)Γ(2k + 2m + 1))` is the true one divided by `2(k + 2m)(2k + 4m + 1)²`; the printed
formula fails in dimension `2m + 3` for every `m ≥ 1` (at `k = 0`, `x = y = 0`).
The statement as printed is refuted here. -/
theorem corollary_3_5_printed [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 3) :
    ¬ ∀ (k : ℕ) (x y : E), (laplacianXY^[m] (solidZonal (1 / 2) (k + 2 * m))) x y =
      (-1) ^ m * Real.Gamma (m + 1) * Real.Gamma (2 * m + 2) * Real.Gamma (k + m + 1) *
          Real.Gamma (2 * k + 4 * m + 1) /
        (2 * (k + 2 * m) * (2 * k + 2 * m + 1) ^ 2 * Real.Gamma (k + 2 * m + 1) *
          Real.Gamma (2 * k + 2 * m + 1)) * solidZonal (1 / 2 + m) k x y := sorry

/-- **Corollary 3.6** [ADW21, Corollary 3.6 and (3.2), p. 14]: in dimension `N = 2m + 2`,
`m ≥ 1`, `(Δ_y Δ_x)^m Z_{k+2m}^0 = β̂_k^m Z_k^m`, `Z_p^0 = 2T_p(w)(|x||y|)^p`, with
`β̂_k^m = (−1)^m 4^{2m} (k + 2m) Γ(m + 1)³ Γ(k + 2m + 1)/((k + m) Γ(k + m + 1))`. -/
theorem corollary_3_6_a [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) (x y : E) :
    (laplacianXY^[m] (fun x y => 2 * solidChebyshev (k + 2 * m) x y)) x y =
      (-1) ^ m * 4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 * Real.Gamma (k + 2 * m + 1) /
          ((k + m) * Real.Gamma (k + m + 1)) * solidZonal m k x y := sorry

/-- **Corollary 3.6 for `Z_p^0/2`**: in dimension `N = 2m + 2`, `m ≥ 1`,
`(Δ_y Δ_x)^m [(|x||y|)^{k+2m} T_{k+2m}(w)] = ½ β̂_k^m Z_k^m`, the form used for
[ADW21, Theorem 4.5, (4.5), p. 18]. -/
theorem corollary_3_6_b [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) (x y : E) :
    (laplacianXY^[m] (fun x y => solidChebyshev (k + 2 * m) x y)) x y =
      1 / 2 * ((-1) ^ m * 4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 *
        Real.Gamma (k + 2 * m + 1) / ((k + m) * Real.Gamma (k + m + 1))) * solidZonal m k x y := sorry

/-- **Remark 3.7, first formula** [ADW21, Remark 3.7, p. 14]: for `λ > 0`, `N = 2(λ + m) + 2`
and `|y| = 1`, `Δ_x^m [|x|^{k+2m} C_{k+2m}^λ(w)] = (−1)^m 4^m Γ(λ + m)/Γ(λ) Γ(m + 1)
|x|ᵏ C_k^{λ+m}(w)`. -/
theorem remark_3_7_a [FiniteDimensional ℝ E] {μ : ℝ} (hμ : 0 < μ) {m : ℕ}
    (hN : (Module.finrank ℝ E : ℝ) = 2 * (μ + m) + 2) (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => solidGegenbauer μ (k + 2 * m) x y)) x =
      (-1) ^ m * 4 ^ m * Real.Gamma (μ + m) / Real.Gamma μ * Real.Gamma (m + 1) *
        solidGegenbauer (μ + m) k x y := sorry

/-- **Remark 3.7, second formula** [ADW21, Remark 3.7, p. 14]: in dimension `N = 2m + 3`, for
`|y| = 1`, `Δ_x^m Z_{k+2m}^{1/2}(·, y) = (−1)^m (2k + 4m + 1)/(2k + 2m + 1) Γ(2m + 2)
Z_k^{1/2+m}(·, y)`. -/
theorem remark_3_7_b [FiniteDimensional ℝ E] {m : ℕ} (hN : Module.finrank ℝ E = 2 * m + 3)
    (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => solidZonal (1 / 2) (k + 2 * m) x y)) x =
      (-1) ^ m * ((2 * k + 4 * m + 1) / (2 * k + 2 * m + 1)) * Real.Gamma (2 * m + 2) *
        solidZonal (1 / 2 + m) k x y := sorry

/-- **Remark 3.7, third formula** [ADW21, Remark 3.7, p. 14]: in dimension `N = 2m + 2`,
`m ≥ 1`, for `|y| = 1`, `Δ_x^m Z_{k+2m}^0(·, y) = (−1)^m 4^m (k + 2m)/(k + m) (m!)² Z_k^m(·, y)`,
`Z_p^0 = 2T_p(w)(|x||y|)^p`. -/
theorem remark_3_7_c [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => 2 * solidChebyshev (k + 2 * m) x y)) x =
      (-1) ^ m * 4 ^ m * ((k + 2 * m) / (k + m)) * (m.factorial : ℝ) ^ 2 *
        solidZonal m k x y := sorry

/-- **Remark 3.7, third formula, for `Z_p^0/2`**: in dimension `N = 2m + 2`, `m ≥ 1`, `|y| = 1`,
`Δ_x^m [(|x||y|)^{k+2m} T_{k+2m}(w)] = ½ (−1)^m 4^m (k + 2m)/(k + m) (m!)² Z_k^m(·, y)`, the form
used for [ADW21, Remark 4.6, p. 18]. -/
theorem remark_3_7_d [FiniteDimensional ℝ E] {m : ℕ} (hm : 1 ≤ m)
    (hN : Module.finrank ℝ E = 2 * m + 2) (k : ℕ) {y : E} (hy : ‖y‖ = 1) (x : E) :
    (laplacian^[m] (fun x => solidChebyshev (k + 2 * m) x y)) x =
      1 / 2 * ((-1) ^ m * 4 ^ m * ((k + 2 * m) / (k + m)) * (m.factorial : ℝ) ^ 2) *
        solidZonal m k x y := sorry

/-- **[ADW21, Appendix A, p. 22, the case `ℓ = k`]**: for `x ≠ 0`, `y ≠ 0`, with `C_m = 0` for
`m < 0`, `Δₓ[C_k^λ(w)|x|^k] = 2λ(2λ + 2 − N)wC_{k−1}^{λ+1}(w)|x|^{k−2}
+ k(N − 2 − 2λ)C_k^λ(w)|x|^{k−2} = (2λ + 2 − N)|x|^{k−2}[2λwC_{k−1}^{λ+1}(w) − kC_k^λ(w)]
= (2λ + 2 − N)|x|^{k−2}(2λ)C_{k−2}^{λ+1}(w)`. -/
theorem appendix_A_a [FiniteDimensional ℝ E] (μ : ℝ) (k : ℕ) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k) x =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((k : ℤ) - 2) +
        k * (Module.finrank ℝ E - 2 - 2 * μ) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((k : ℤ) - 2)) ∧
    (Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k) x =
      (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
        (2 * μ * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) -
          k * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)))) ∧
    (Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k) x =
      (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
        (2 * μ * (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) := sorry

/-- **[ADW21, Appendix A, p. 22]**, corrected: for `y ≠ 0`, `k ≥ 2`, `λ > −1/2`, `λ ≠ 0`,
`C_k^λ(w)|x|^k` is harmonic in `x` off the origin iff `λ = (N − 2)/2`.  The hypotheses `k ≥ 2` and
`λ ≠ 0` are needed: `C_0^λ(w)|x|⁰ = 1` and `C_1^λ(w)|x| = 2λ⟨x, y⟩/|y|` are harmonic for every
`λ`, and `C_k^0 = 0` for `k ≥ 1`
(`not_forall_harmonicOnNhd_gegenbauer_mul_norm_pow_self_iff_printed` refutes the printed
statement). -/
theorem appendix_A_b [FiniteDimensional ℝ E] {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) {k : ℕ}
    (hk : 2 ≤ k) {y : E} (hy : y ≠ 0) :
    HarmonicOnNhd
        (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k)
        {0}ᶜ ↔
      μ = (Module.finrank ℝ E - 2) / 2 := sorry

/-- **The printed harmonicity criterion of [ADW21, Appendix A, p. 22] fails**: "`C_k^λ(w)|x|^k`
is harmonic iff `2λ + 2 − N = 0`" is false for `k = 0`, `λ = N/2`, where the function is the
constant `1`.
The statement as printed is refuted here. -/
theorem appendix_A_printed_a [FiniteDimensional ℝ E] {y : E} (hy : y ≠ 0) :
    ¬ ∀ (k : ℕ) (μ : ℝ), -1 / 2 < μ →
      (HarmonicOnNhd
          (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ k)
          {0}ᶜ ↔
        2 * μ + 2 - Module.finrank ℝ E = 0) := sorry

/-- **The key formula of [ADW21, Appendix A, p. 22] in `y`**: for `x ≠ 0`, `y ≠ 0`,
`Δ_y[C_k^λ(w)|y|^ℓ] = |y|^{ℓ−2}{2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w)
+ (ℓ − k)(N + k + ℓ − 2)C_k^λ(w)}`. -/
theorem appendix_A_c [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun y' : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) *
        ‖y'‖ ^ ℓ) y =
      ‖y‖ ^ ((ℓ : ℤ) - 2) * (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
        ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := sorry

/-- **The key formula of [ADW21, Appendix A, p. 22] in `y`, for `C_{k−2}^{λ+1}`**: for `x ≠ 0`,
`y ≠ 0`, with `C_m = 0` for `m < 0`,
`Δ_y[C_{k−2}^{λ+1}(w)|y|^ℓ] = |y|^{ℓ−2}{(2λ + 2)(2λ + 4 − N)C_{k−4}^{λ+2}(w)
+ (ℓ − k + 2)(N + k + ℓ − 4)C_{k−2}^{λ+1}(w)}`. -/
theorem appendix_A_d [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
        (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) y =
      ‖y‖ ^ ((ℓ : ℤ) - 2) * ((2 * μ + 2) * (2 * μ + 4 - Module.finrank ℝ E) *
          (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
        ((ℓ : ℝ) - k + 2) * (Module.finrank ℝ E + k + ℓ - 4) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0)) := sorry

/-- **[ADW21, Proposition A.1, p. 23, first line]**, corrected: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`,
with `C_m = 0` for `m < 0`,
`Δ_yΔₓ[C_k^λ(w)|x|^ℓ|y|^ℓ] = |x|^{ℓ−2}{2λ(2λ + 2 − N)Δ_y[C_{k−2}^{λ+1}(w)|y|^ℓ]
+ (ℓ − k)(N + k + ℓ − 2)Δ_y[C_k^λ(w)|y|^ℓ]}`; the source repeats the factor `|x|^{ℓ−2}` in the
second term (`not_forall_laplacianXY_gegenbauer_mul_norm_pow_printed`). -/
theorem proposition_A_1_a [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ ℓ * ‖y‖ ^ ℓ) x y =
      ‖x‖ ^ ((ℓ : ℤ) - 2) * (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          Δ (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) y +
        ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          Δ (fun y' : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) *
            ‖y'‖ ^ ℓ) y) := sorry

/-- **[ADW21, Proposition A.1, p. 23, second line]**: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`, with
`C_m = 0` for `m < 0`, `Δ_yΔₓ[C_k^λ(w)|x|^ℓ|y|^ℓ] = (|x||y|)^{ℓ−2}{(ℓ − k)(N + k + ℓ − 2)
[2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w) + (ℓ − k)(N + k + ℓ − 2)C_k^λ(w)]
+ 2λ(2λ + 2 − N)[(2λ + 2)(2λ + 4 − N)C_{k−4}^{λ+2}(w)
+ (ℓ − k + 2)(N + k + ℓ − 4)C_{k−2}^{λ+1}(w)]}`. -/
theorem proposition_A_1_b [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ ℓ * ‖y‖ ^ ℓ) x y =
      (‖x‖ * ‖y‖) ^ ((ℓ : ℤ) - 2) * (((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
            (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
            ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
              (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) +
        2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          ((2 * μ + 2) * (2 * μ + 4 - Module.finrank ℝ E) *
            (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
            ((ℓ : ℝ) - k + 2) * (Module.finrank ℝ E + k + ℓ - 4) *
              (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
                (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) := sorry

/-- **The misprint in [ADW21, Proposition A.1, p. 23, first line]**: with the factor `|x|^{ℓ−2}`
repeated in the second term the line fails on `ℝ²` at `x = 2e₀`, `y = e₀`, `λ = 1`, `k = 0`,
`ℓ = 1` (the two sides are `1/2` and `1/4`).
The statement as printed is refuted here. -/
theorem proposition_A_1_printed :
    ¬ ∀ (μ : ℝ) (k ℓ : ℕ) (x y : EuclideanSpace ℝ (Fin 2)), x ≠ 0 → y ≠ 0 →
      laplacianXY (fun x y : EuclideanSpace ℝ (Fin 2) =>
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ℓ * ‖y‖ ^ ℓ) x y =
        ‖x‖ ^ ((ℓ : ℤ) - 2) *
          (2 * μ * (2 * μ + 2 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) *
            Δ (fun y' : EuclideanSpace ℝ (Fin 2) =>
              (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
                (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ ℓ) y +
          ((ℓ : ℝ) - k) * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + k + ℓ - 2) *
            ‖x‖ ^ ((ℓ : ℤ) - 2) *
            Δ (fun y' : EuclideanSpace ℝ (Fin 2) =>
              (gegenbauerPolynomial μ k).eval (inner ℝ x y' / (‖x‖ * ‖y'‖)) * ‖y'‖ ^ ℓ) y) := sorry

/-- **[ADW21, Appendix A, p. 22, the double Laplacian for `ℓ = k`]**: for `x ≠ 0`, `y ≠ 0`, with
`C_m = 0` for `m < 0`,
`Δ_yΔₓ[C_k^λ(w)|x|^k|y|^k] = Δ_y[2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w)|x|^{k−2}|y|^k]
= 2λ(2λ + 2 − N)|x|^{k−2}Δ_y[C_{k−2}^{λ+1}(w)|y|^k]
= 2λ(2λ + 2 − N)(|x||y|)^{k−2}[2(N + 2k − 4)C_{k−2}^{λ+1}(w)
+ (2λ + 2)(2λ + 4 − N)C_{k−4}^{λ+2}(w)]
= (|x||y|)^{k−2}{2λ(2λ + 2 − N)2(N + 2k − 4)C_{k−2}^{λ+1}(w)
+ 2λ(2λ + 2)(2λ + 2 − N)(2λ + 4 − N)C_{k−4}^{λ+2}(w)}`. -/
theorem appendix_A_e [FiniteDimensional ℝ E] (μ : ℝ) (k : ℕ) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      Δ (fun y' : E => 2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
        (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖x‖ ^ ((k : ℤ) - 2) * ‖y'‖ ^ k) y) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * ‖x‖ ^ ((k : ℤ) - 2) *
        Δ (fun y' : E => (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
          (inner ℝ x y' / (‖x‖ * ‖y'‖)) else 0) * ‖y'‖ ^ k) y) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2) *
        (2 * (Module.finrank ℝ E + 2 * k - 4) *
            (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
          (2 * μ + 2) * (2 * μ + 4 - Module.finrank ℝ E) *
            (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2) *
        (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * 2 * (Module.finrank ℝ E + 2 * k - 4) *
            (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
          2 * μ * (2 * μ + 2) * (2 * μ + 2 - Module.finrank ℝ E) *
            (2 * μ + 4 - Module.finrank ℝ E) *
            (if 4 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) := sorry

/-- **[ADW21, Appendix A, p. 23, the case `N = 6`, `λ = 1`, `ℓ = k`]**: for `x ≠ 0`, `y ≠ 0`,
with `C_m = 0` for `m < 0`, `Δ_{6,y}Δ_{6,x}[C_k^1(w)|x|^k|y|^k]
= (|x||y|)^{k−2}{2(2 + 2 − 6)2(6 + 2k − 4)C_{k−2}^{1+1}(w)
+ 2(2 + 2)(2 + 2 − 6)(2 + 4 − 6)C_{k−4}^{1+2}(w)} = −16(1 + k)C_{k−2}^2(w)(|x||y|)^{k−2}`. -/
theorem appendix_A_f [FiniteDimensional ℝ E] (hN : Module.finrank ℝ E = 6) (k : ℕ) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (laplacianXY (fun x y : E => (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2) *
        (2 * (2 + 2 - 6) * 2 * (6 + 2 * k - 4) *
            (if 2 ≤ k then (gegenbauerPolynomial (1 + 1) (k - 2)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
          2 * (2 + 2) * (2 + 2 - 6) * (2 + 4 - 6) *
            (if 4 ≤ k then (gegenbauerPolynomial (1 + 2) (k - 4)).eval
              (inner ℝ x y / (‖x‖ * ‖y‖)) else 0))) ∧
    (laplacianXY (fun x y : E => (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
        ‖x‖ ^ k * ‖y‖ ^ k) x y =
      -16 * (1 + k) *
        (if 2 ≤ k then (gegenbauerPolynomial 2 (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * (‖x‖ * ‖y‖) ^ ((k : ℤ) - 2)) := sorry

/-- **`K² = 1`** [ADW21, p. 5] off the origin. -/
theorem page_5 (f : E → ℝ) {x : E} (hx : x ≠ 0) :
    realKelvin (realKelvin f) x = f x := sorry

/-- **The Kelvin inversion of a homogeneous function** [ADW21, (1.5), p. 5]: for `p` positively
homogeneous of degree `k`, `K[p](x) = |x|^{2−N−2k} p(x)`, `x ≠ 0`. -/
theorem equation_1_5 {p : E → ℝ} {k : ℝ} (hp : ∀ t : ℝ, 0 < t → ∀ z, p (t • z) = t ^ k * p z)
    {x : E} (hx : x ≠ 0) :
    realKelvin p x = ‖x‖ ^ ((2 : ℝ) - Module.finrank ℝ E - 2 * k) * p x := sorry

/-- **Theorem 2.2 of [ADW21, p. 9]**, Gegenbauer form: for `x ≠ 0` and every `y`, `k`,
`(K⟨y, ∇ₓ⟩K)ᵏ[1](x) = (−1)ᵏ k! C_k^λ(w) (|x||y|)ᵏ`, `λ = (N − 2)/2`, `N = dim E`. -/
theorem theorem_2_2_a {x : E} (hx : x ≠ 0) (y : E) (k : ℕ) :
    (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x =
      (-1) ^ k * k ! * solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y := sorry

/-- **Theorem 2.2 of [ADW21, p. 9]**, zonal form: for `x ≠ 0`, `λ = (N − 2)/2 ≠ 0`,
`(K⟨y, ∇ₓ⟩K)ᵏ[1](x) = (−1)ᵏ k! λ/(λ + k) Z_k^λ(x, y)`. -/
theorem theorem_2_2_b [FiniteDimensional ℝ E] (hN : Module.finrank ℝ E ≠ 2) {x : E} (hx : x ≠ 0)
    (y : E) (k : ℕ) :
    (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x =
      (-1) ^ k * k ! * ((((Module.finrank ℝ E : ℝ) - 2) / 2) /
        ((((Module.finrank ℝ E : ℝ) - 2) / 2) + k)) *
        solidZonal (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y := sorry

/-- **Lemma 2.1 of [ADW21, p. 9]**, the computation of its proof: `(K⟨y, ∇ₓ⟩K)[1](x) =
−(N − 2)⟨x, y⟩` (the paper's `−(n − 1)⟨x, y⟩`), `x ≠ 0`. -/
theorem lemma_2_1 {x : E} (hx : x ≠ 0) (y : E) :
    kelvinLadder y (fun _ => (1 : ℝ)) x = -((Module.finrank ℝ E : ℝ) - 2) * inner ℝ x y := sorry

/-- **The raising step** in the proof of [ADW21, Theorem 2.2, p. 9]: for `x ≠ 0`,
`(K⟨y, ∇ₓ⟩K)[C_ℓ^λ(w)(|x||y|)^ℓ](x) = −(ℓ + 1) C_{ℓ+1}^λ(w)(|x||y|)^{ℓ+1}`, `λ = (N − 2)/2`. -/
theorem theorem_2_2_c {x : E} (hx : x ≠ 0) (y : E) (ℓ : ℕ) :
    kelvinLadder y (fun z => solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) ℓ z y) x =
      -(ℓ + 1 : ℝ) * solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) (ℓ + 1) x y := sorry

/-- **The generating function (2.3) of [ADW21, p. 11] in solid form**: for every real `μ` and
`|x||y| < 1`, `∑_k C_k^μ(w)(|x||y|)ᵏ = (1 − 2⟨x, y⟩ + |x|²|y|²)^{−μ}`. -/
theorem equation_2_3 (μ : ℝ) {x y : E} (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k => solidGegenbauer μ k x y)
      (1 / (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^ μ) := sorry

/-- **The translation form of [ADW21, Corollary 2.4, p. 10]**: for `x ≠ 0`,
`(K exp(−⟨y, ∇ₓ⟩) K)[1](x) = (1 − 2⟨x, y⟩ + |x|²|y|²)^{−λ}`, `λ = (N − 2)/2`. -/
theorem corollary_2_4_a {x : E} (hx : x ≠ 0) (y : E) :
    kelvinTranslate y (fun _ => (1 : ℝ)) x =
      1 / (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^
        (((Module.finrank ℝ E : ℝ) - 2) / 2) := sorry

/-- **[ADW21, Corollary 2.4, p. 10]**, the series: for `x ≠ 0` and `|x||y| < 1`,
`exp(−K⟨y, ∇ₓ⟩K)[1](x) = ∑_k (−1)ᵏ/k! (K⟨y, ∇ₓ⟩K)ᵏ[1](x) = ∑_k C_k^λ(w)(|x||y|)ᵏ
= (1 − 2⟨x, y⟩ + |x|²|y|²)^{−λ}`.  The paper's hypothesis `1 − 2⟨x, y⟩ + |x|²|y|² ≠ 0` follows
from `|x||y| < 1` (`one_sub_two_inner_add_nonneg`). -/
theorem corollary_2_4_b {x : E} (hx : x ≠ 0) {y : E} (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k : ℕ => (-1) ^ k / (k ! : ℝ) * (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x)
      (1 / (1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2) ^
        (((Module.finrank ℝ E : ℝ) - 2) / 2)) := sorry

/-- **[ADW21, Corollary 2.4, p. 10]**, the translation form of `(2.2)`: for `x ≠ 0` and
`|x||y| < 1`, `(K exp(−⟨y, ∇ₓ⟩) K)[1](x) = ∑_k C_k^λ(w)(|x||y|)ᵏ`. -/
theorem corollary_2_4_c {x : E} (hx : x ≠ 0) {y : E} (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k => solidGegenbauer (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y)
      (kelvinTranslate y (fun _ => (1 : ℝ)) x) := sorry

/-- **`(1 + (r/λ)∂_r)(1 − 2rw + r²)^{−λ} = (1 − r²)/(1 − 2rw + r²)^{λ+1}`** [ADW21, proof of
Corollary 2.5, p. 11], for `λ ≠ 0`, `|w| ≤ 1` and `1 − 2rw + r² ≠ 0`. -/
theorem corollary_2_5_a {μ : ℝ} (hμ : μ ≠ 0) {w r : ℝ} (hw : |w| ≤ 1)
    (hr : 1 - 2 * r * w + r ^ 2 ≠ 0) :
    (1 - 2 * r * w + r ^ 2) ^ (-μ) +
        r / μ * deriv (fun s : ℝ => (1 - 2 * s * w + s ^ 2) ^ (-μ)) r =
      (1 - r ^ 2) / (1 - 2 * r * w + r ^ 2) ^ (μ + 1) := sorry

/-- **The Poisson kernel as the zonal series** [ADW21, p. 11] (quoting Axler–Bourdon–Ramey,
Theorem 5.33):
for `λ = (N − 2)/2 ≠ 0` and `|x||y| < 1`, `P(x, y) = ∑_k Z_k^λ(x, y)`. -/
theorem page_11 (hN : Module.finrank ℝ E ≠ 2) {x y : E} (hxy : ‖x‖ * ‖y‖ < 1) :
    HasSum (fun k => solidZonal (((Module.finrank ℝ E : ℝ) - 2) / 2) k x y)
      (twoPointPoissonKernel x y) := sorry

/-- **[ADW21, Corollary 2.5, p. 11]**: the Poisson kernel is
`P(x, y) = (1 + (r/λ)∂_r)(K exp(−⟨y, ∇ₓ⟩) K)[1](x)`, `r = |x||y|`, `λ = (N − 2)/2 ≠ 0`; at
fixed `w` the operator `r∂_r` is the Euler operator `d/dt|_{t=1}` of `y ↦ ty`.  For `x ≠ 0` and
`1 − 2⟨x, y⟩ + |x|²|y|² ≠ 0`. -/
theorem corollary_2_5_b (hN : Module.finrank ℝ E ≠ 2) {x y : E} (hx : x ≠ 0)
    (hQ : 1 - 2 * inner ℝ x y + ‖x‖ ^ 2 * ‖y‖ ^ 2 ≠ 0) :
    twoPointPoissonKernel x y =
      kelvinTranslate y (fun _ => (1 : ℝ)) x +
        1 / (((Module.finrank ℝ E : ℝ) - 2) / 2) *
          deriv (fun t : ℝ => kelvinTranslate (t • y) (fun _ => (1 : ℝ)) x) 1 := sorry

/-- **[ADW21, p. 19]**: `⟨x, y⟩/|x|^{n+1} = 1/(1 − n) ⟨y, ∇ₓ⟩K[1](x)`, `N = n + 1 ≠ 2`, `x ≠ 0`. -/
theorem page_19_a (hN : Module.finrank ℝ E ≠ 2) {x : E} (hx : x ≠ 0) (y : E) :
    inner ℝ x y / ‖x‖ ^ Module.finrank ℝ E =
      1 / (2 - (Module.finrank ℝ E : ℝ)) * dirDeriv y (realKelvin (fun _ => (1 : ℝ))) x := sorry

/-- **[ADW21, p. 19]**: for `k ≥ 0`, `x ≠ 0`, `y ≠ 0`, the Chebyshev kernel of degree `k + 1` is
`((x y^c)^{−(k+1)})₀ = |y|^{−2k} (−1)ᵏ/k! ⟨y, ∇ₓ⟩ᵏ [x ↦ ⟨x, y⟩/(|x|²|y|²)]`. -/
theorem page_19_b {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    solidChebyshevInv (k + 1) x y =
      1 / ‖y‖ ^ (2 * k) * ((-1) ^ k / (k ! : ℝ)) *
        (dirDeriv y)^[k] (fun z => inner ℝ z y / (‖z‖ ^ 2 * ‖y‖ ^ 2)) x := sorry

/-- **`Δ(⟨y, x⟩ (|x|²)^a) = 2a(2a + N) ⟨y, x⟩ (|x|²)^{a−1}`** off the origin [ADW21, p. 19]. -/
theorem page_19_c [FiniteDimensional ℝ E] (y : E) (a : ℝ) {x : E} (hx : x ≠ 0) :
    Δ (fun z => inner ℝ y z * (‖z‖ ^ 2) ^ a) x =
      2 * a * (2 * a + Module.finrank ℝ E) * (inner ℝ y x * (‖x‖ ^ 2) ^ (a - 1)) := sorry

/-- **[ADW21, p. 19]**: for `n = N − 1 = 2m + 1` odd and `x ≠ 0`,
`Δᵐ [x ↦ ⟨x, y⟩/|x|²] = (−4)ᵐ (m!)² ⟨x, y⟩/|x|^{n+1}`. -/
theorem page_19_d [FiniteDimensional ℝ E] {m : ℕ} (hN : Module.finrank ℝ E = 2 * m + 2) {x : E}
    (hx : x ≠ 0) (y : E) :
    laplacian^[m] (fun z => inner ℝ z y / ‖z‖ ^ 2) x =
      (-4) ^ m * (m ! : ℝ) ^ 2 * (inner ℝ x y / ‖x‖ ^ Module.finrank ℝ E) := sorry

/-- **[ADW21, (5.1), p. 19], corrected**: for `n = N − 1 = 2m + 1` odd with `m ≥ 1` (`n ≥ 3`),
`k ≥ 1`, `x ≠ 0`, `y ≠ 0`,
`K[Δᵐ ((x y^c)^{−k})₀](x) = |y|^{−2k} (−4)ᵐ(m!)²/(n − 1) (−1)ᵏ/(k − 1)! (K⟨y, ∇ₓ⟩K)ᵏ[1](x)`.
The printed constant `(n − 2)! i^{n−1}` is wrong
(`not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_printed`). -/
theorem equation_5_1 [FiniteDimensional ℝ E] {m : ℕ} (hm : 0 < m)
    (hN : Module.finrank ℝ E = 2 * m + 2) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    realKelvin (laplacian^[m] (fun z => solidChebyshevInv k z y)) x =
      1 / ‖y‖ ^ (2 * k) * ((-4) ^ m * (m ! : ℝ) ^ 2 / (2 * m + 1 - 1)) *
        ((-1) ^ k / ((k - 1) ! : ℝ)) * (kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x := sorry

/-- **[ADW21, Theorem 5.1, (5.2), p. 20], corrected**: for `n = N − 1 = 2m + 1` odd with
`m ≥ 1`, `k ≥ 1`, `x ≠ 0`, `y ≠ 0`, with `((x y^{−1})^{−k})₀ = |y|^{2k} ((x y^c)^{−k})₀`,
`K[Δᵐ ((x y^{−1})^{−k})₀](x) = (−4)ᵐ (m!)² k/(2k + n − 1) Z_k^m(x, y)`, i.e. the constant is
`λₙ i^{n−1} k/(2k + n − 1)` with `λₙ = 2^{n−1} Γ((n + 1)/2)²`.  The printed constant
`(n − 1)! i^{n−1} k/(2k + n − 1)` is wrong, off by `4ᵐ(m!)²/(2m)!`
(`not_forall_realKelvin_laplacian_iterate_solidChebyshevInv_eq_solidZonal_printed`). -/
theorem theorem_5_1_a [FiniteDimensional ℝ E] {m : ℕ} (hm : 0 < m)
    (hN : Module.finrank ℝ E = 2 * m + 2) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    realKelvin (laplacian^[m] (fun z => ‖y‖ ^ (2 * k) * solidChebyshevInv k z y)) x =
      (-4) ^ m * (m ! : ℝ) ^ 2 * ((k : ℝ) / (2 * k + (2 * m + 1) - 1)) *
        solidZonal (m : ℝ) k x y := sorry

/-- **[ADW21, Theorem 5.1 at `n = 1`, Remark 5.2 and (1.17)]**: in the plane (`N = 2`, `m = 0`,
no Laplacian), for `x ≠ 0`, `y ≠ 0`, `K[((x y^{−1})^{−k})₀](x) = (|x||y|)ᵏ T_k(w)`, which is
`½ Z_k^0(x, y)` with the planar zonal harmonic `Z_k^0 = 2 (|x||y|)ᵏ T_k(w)` of (1.14). -/
theorem theorem_5_1_b (hN : Module.finrank ℝ E = 2) {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    realKelvin (fun z => ‖y‖ ^ (2 * k) * solidChebyshevInv k z y) x = solidChebyshev k x y := sorry

/-- **The Gamma display of [ADW21, §5, p. 19]**: with
`γ_{k,a} = iᵏ Γ((k + a)/2)/Γ((k + n + 1 − a)/2)` of (1.3), for `n ≥ 1`,
`γ_{1,n}/γ_{1,2} = Γ((n + 1)/2) Γ(n/2)/(Γ(1) Γ(3/2)) = 2^{2−n} Γ(n) = 2^{2−n} (n − 1)!`.
(Stein's constant has the further factor `2^{a−(n+1)/2}`, which (1.3) omits; its ratio
`2^{n−2}` cancels the `2^{2−n}` here, and this is the source of the wrong constants of (5.1) and
Theorem 5.1.) -/
theorem section_5_a {n : ℕ} (hn : 1 ≤ n) :
    Complex.I ^ 1 * ((Real.Gamma ((1 + n) / 2) / Real.Gamma ((1 + n + 1 - n) / 2) : ℝ) : ℂ) /
        (Complex.I ^ 1 * ((Real.Gamma ((1 + 2) / 2) / Real.Gamma ((1 + n + 1 - 2) / 2) : ℝ) : ℂ)) =
      ((Real.Gamma ((n + 1) / 2) * Real.Gamma (n / 2) / (Real.Gamma 1 * Real.Gamma (3 / 2)) : ℝ) :
        ℂ) ∧
    Real.Gamma ((n + 1) / 2) * Real.Gamma (n / 2) / (Real.Gamma 1 * Real.Gamma (3 / 2)) =
      2 ^ ((2 : ℝ) - n) * Real.Gamma n ∧
    2 ^ ((2 : ℝ) - n) * Real.Gamma n = 2 ^ ((2 : ℝ) - n) * ((n - 1) ! : ℝ) := sorry

/-- **The printed [ADW21, Theorem 5.1, (5.2), p. 20] is false**: the constant
`(n − 1)! i^{n−1} k/(2k + n − 1)` fails at `n = 3`, `k = 1`, `x = y = e₀`: the left side is
`−4⟨x, y⟩ = −4`, the printed right side `2! · i² · ¼ · Z_1^1(e₀, e₀) = −2`.
The statement as printed is refuted here. -/
theorem theorem_5_1_printed_a :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin 4)), x ≠ 0 → y ≠ 0 → ∀ k : ℕ, 0 < k →
      ((realKelvin (laplacian^[1] (fun z => ‖y‖ ^ (2 * k) * solidChebyshevInv k z y)) x : ℝ) :
          ℂ) =
        (((3 - 1) ! : ℕ) : ℂ) * Complex.I ^ (3 - 1) * ((k : ℂ) / (2 * k + 3 - 1)) *
          (solidZonal ((3 - 1) / 2 : ℝ) k x y : ℂ) := sorry

/-- **The printed [ADW21, (5.1), p. 19] is false**: the constant `(n − 2)! i^{n−1}` fails at
`n = 3`, `k = 1`, `x = y = e₀`: the left side is `2 (K⟨y, ∇ₓ⟩K)[1](e₀) = −4`, the printed right
side `1! · i² · (−1)/0! · (K⟨y, ∇ₓ⟩K)[1](e₀) = −2`.
The statement as printed is refuted here. -/
theorem equation_5_1_printed :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin 4)), x ≠ 0 → y ≠ 0 → ∀ k : ℕ, 0 < k →
      ((realKelvin (laplacian^[1] (fun z => solidChebyshevInv k z y)) x : ℝ) : ℂ) =
        ((1 / ‖y‖ ^ (2 * k) : ℝ) : ℂ) * (((3 - 2) ! : ℕ) : ℂ) * Complex.I ^ (3 - 1) *
          (((-1) ^ k / ((k - 1) ! : ℝ) : ℝ) : ℂ) *
            ((kelvinLadder y)^[k] (fun _ => (1 : ℝ)) x : ℂ) := sorry

/-- **The derivative of `|x|^α`** [ADW21, §2, p. 8]: off the origin, `∇|x|^α = α|x|^{α−2} x`. -/
theorem section_2_a (α : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun z : E => ‖z‖ ^ α) ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x) x := sorry

/-- **[ADW21, §2, p. 8]**: `∂_e |x|^α = α⟨x, e⟩|x|^{α−2}`, off the origin. -/
theorem section_2_b (α : ℝ) {x : E} (hx : x ≠ 0) (e : E) :
    fderiv ℝ (fun z : E => ‖z‖ ^ α) x e = α * inner ℝ x e * ‖x‖ ^ (α - 2) := sorry

/-- The gradient of `w = ⟨x, y⟩/(|x||y|)` in `x` [ADW21, (2.1), p. 8]:
`∇ₓw = y/(|x||y|) − ⟨x, y⟩ x/(|x|³|y|)`. -/
theorem equation_2_1_a {x : E} (hx : x ≠ 0) (y : E) :
    HasFDerivAt (fun z : E => inner ℝ z y / (‖z‖ * ‖y‖))
      (innerSL ℝ ((‖x‖ * ‖y‖)⁻¹ • y - (inner ℝ x y / (‖x‖ ^ 3 * ‖y‖)) • x)) x := sorry

/-- **[ADW21, (2.1), p. 8]** in a direction `e`: off the origin,
`∂_e w = ⟨y, e⟩/(|x||y|) − ⟨x, y⟩⟨x, e⟩/(|x|³|y|)`. -/
theorem equation_2_1_b {x : E} (hx : x ≠ 0) (y e : E) :
    fderiv ℝ (fun z : E => inner ℝ z y / (‖z‖ * ‖y‖)) x e =
      inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y * inner ℝ x e / (‖x‖ ^ 3 * ‖y‖) := sorry

/-- **[ADW21, (A.1), p. 21]**, corrected, in a direction `e`: for `x ≠ 0`, `y ≠ 0`,
`∂_e² w = (−2⟨x, e⟩⟨y, e⟩ − ⟨x, y⟩|e|² + 3⟨x, y⟩⟨x, e⟩²/|x|²)/(|x|³|y|)`. -/
theorem equation_A_1_a {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (e : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : E => inner ℝ z y / (‖z‖ * ‖y‖)) z e) x e =
      (-2 * inner ℝ x e * inner ℝ y e - inner ℝ x y * ‖e‖ ^ 2 +
        3 * inner ℝ x y * inner ℝ x e ^ 2 / ‖x‖ ^ 2) / (‖x‖ ^ 3 * ‖y‖) := sorry

/-- **The Laplacian of `f(w)|x|^α`**, `w = ⟨x, y⟩/(|x||y|)`, for a polynomial `f`, off the origin
(the computation of [ADW21, Appendix A, p. 22] for a general profile): with `N = dim E`,
`Δₓ[f(w)|x|^α] = |x|^{α−2}(α(α + N − 2) f(w) + (1 − w²) f''(w) − (N − 1) w f'(w))`. -/
theorem appendix_A_g [FiniteDimensional ℝ E] (f : ℝ[X]) (α : ℝ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => f.eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ α) x =
      ‖x‖ ^ (α - 2) * (α * (α + Module.finrank ℝ E - 2) *
          f.eval (inner ℝ x y / (‖x‖ * ‖y‖)) +
        (1 - (inner ℝ x y / (‖x‖ * ‖y‖)) ^ 2) *
          (derivative (derivative f)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) -
        (Module.finrank ℝ E - 1) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (derivative f).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := sorry

/-- **[ADW21, Appendix A, p. 22, second line of the first display]**: for `x ≠ 0`, `y ≠ 0`,
`ℓ ∈ ℕ`, with `C_m = 0` for `m < 0`,
`Δₓ[C_k^λ(w)|x|^ℓ] = ℓ(N + ℓ − 2)C_k^λ(w)|x|^{ℓ−2} + 2λ(1 − N)wC_{k−1}^{λ+1}(w)|x|^{ℓ−2}
+ 2λ(2λ + 2)(1 − w²)C_{k−2}^{λ+2}(w)|x|^{ℓ−2}`. -/
theorem appendix_A_h [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      ℓ * (Module.finrank ℝ E + ℓ - 2) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
        2 * μ * (1 - Module.finrank ℝ E) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
        2 * μ * (2 * μ + 2) * (1 - (inner ℝ x y / (‖x‖ * ‖y‖)) ^ 2) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) := sorry

/-- **[ADW21, Appendix A, p. 22, last line of the first display]**, by the Gegenbauer equation:
`Δₓ[C_k^λ(w)|x|^ℓ] = 2λ(2λ + 2 − N)wC_{k−1}^{λ+1}(w)|x|^{ℓ−2}
+ [ℓ(N + ℓ − 2) − k(k + 2λ)]C_k^λ(w)|x|^{ℓ−2}` (printed with `n` for `N`). -/
theorem appendix_A_i [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      2 * μ * (2 * μ + 2 - Module.finrank ℝ E) * (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
        (ℓ * (Module.finrank ℝ E + ℓ - 2) - k * (k + 2 * μ)) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((ℓ : ℤ) - 2) := sorry

/-- **The key formula [ADW21, Appendix A, p. 22]**: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`, any `λ`, with
`C_m = 0` for `m < 0`,
`Δₓ[C_k^λ(w)|x|^ℓ] = |x|^{ℓ−2}{2λ(2λ + 2 − N)C_{k−2}^{λ+1}(w) + (ℓ − k)(N + k + ℓ − 2)C_k^λ(w)}`. -/
theorem appendix_A_j [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      ‖x‖ ^ ((ℓ : ℤ) - 2) * (2 * μ * (2 * μ + 2 - Module.finrank ℝ E) *
          (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
        ((ℓ : ℝ) - k) * (Module.finrank ℝ E + k + ℓ - 2) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := sorry

/-- **[ADW21, Appendix A, p. 22, the display after "thanks to formula (1.8)"]**:
`Δₓ[C_k^λ(w)|x|^ℓ] = |x|^{ℓ−2}{(2λ + 2 − N)(2λC_{k−2}^{λ+1}(w) + kC_k^λ(w))
+ (ℓ(N + ℓ − 2) − k(k + 2λ))C_k^λ(w)}`; the identity used is (1.11), not (1.8). -/
theorem appendix_A_k [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      ‖x‖ ^ ((ℓ : ℤ) - 2) * ((2 * μ + 2 - Module.finrank ℝ E) *
          (2 * μ * (if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) +
            k * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) +
        (ℓ * (Module.finrank ℝ E + ℓ - 2) - k * (k + 2 * μ)) *
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) := sorry

/-- **[ADW21, Appendix A, p. 21, the first partial derivative]** in a direction `e`: for `x ≠ 0`,
`ℓ ∈ ℕ`, with `C_{−1} = 0`,
`∂_e[C_k^λ(w)|x|^ℓ] = 2λC_{k−1}^{λ+1}(w)|x|^ℓ(⟨y, e⟩/(|x||y|) − ⟨x, y⟩⟨x, e⟩/(|x|³|y|))
+ ℓC_k^λ(w)|x|^{ℓ−2}⟨x, e⟩`. -/
theorem appendix_A_l (μ : ℝ) (k ℓ : ℕ) {x : E} (hx : x ≠ 0) (y e : E) :
    fderiv ℝ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) *
        ‖z‖ ^ ℓ) x e =
      2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) * inner ℝ x e := sorry

/-- **[ADW21, Appendix A, p. 21, the second partial derivative]**, corrected, in a direction
`e`: for `x ≠ 0`, `y ≠ 0`, `ℓ ∈ ℕ`, with `C_m = 0` for `m < 0`, `∂_e²[C_k^λ(w)|x|^ℓ]` is
`2λ(2λ + 2)C_{k−2}^{λ+2}(w)|x|^ℓ(∂_e w)² + 2λℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}⟨x, e⟩∂_e w
+ 2λC_{k−1}^{λ+1}(w)|x|^ℓ(−⟨x,e⟩⟨y,e⟩/(|x|³|y|) − ⟨x,e⟩⟨y,e⟩/(|x|³|y|) − ⟨x,y⟩|e|²/(|x|³|y|)
+ 3⟨x,y⟩⟨x,e⟩²/(|x|⁵|y|)) + 2λℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}⟨x, e⟩∂_e w
+ C_k^λ(w)ℓ(ℓ − 2)|x|^{ℓ−4}⟨x, e⟩² + ℓC_k^λ(w)|x|^{ℓ−2}|e|²`,
`∂_e w = ⟨y, e⟩/(|x||y|) − ⟨x, y⟩⟨x, e⟩/(|x|³|y|)`; the source prints `−2⟨x,e⟩⟨y,e⟩` for the
second `−⟨x,e⟩⟨y,e⟩` (`not_forall_fderiv_fderiv_gegenbauer_mul_norm_pow_single_printed`). -/
theorem appendix_A_m (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) (e : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : E =>
        (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) z e) x e =
      2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) ^ 2 +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * inner ℝ x e *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) +
        2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (-(inner ℝ x e * inner ℝ y e) / (‖x‖ ^ 3 * ‖y‖) -
            inner ℝ x e * inner ℝ y e / (‖x‖ ^ 3 * ‖y‖) -
            inner ℝ x y * ‖e‖ ^ 2 / (‖x‖ ^ 3 * ‖y‖) +
            3 * inner ℝ x y * inner ℝ x e ^ 2 / (‖x‖ ^ 5 * ‖y‖)) +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * inner ℝ x e *
          (inner ℝ y e / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * inner ℝ x e) +
        (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ℓ * (ℓ - 2) *
          ‖x‖ ^ ((ℓ : ℤ) - 4) * inner ℝ x e ^ 2 +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) * ‖e‖ ^ 2 := sorry

/-- **[ADW21, (2.1), p. 8]**: on `ℝᴺ`, for `x ≠ 0`,
`∂_{x_i} w = y_i/(|x||y|) − ⟨x, y⟩x_i/(|x|³|y|)`. -/
theorem equation_2_1_c {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => inner ℝ z y / (‖z‖ * ‖y‖)) x
        (EuclideanSpace.single i 1) =
      y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i := sorry

/-- **[ADW21, (A.1), p. 21]**, corrected: on `ℝᴺ`, for `x ≠ 0`, `y ≠ 0`,
`∂²_{x_i} w = (1/(|x|³|y|))(−2x_iy_i − ⟨x, y⟩ + 3⟨x, y⟩x_i²/|x|²)`. -/
theorem equation_A_1_b {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    (i : Fin n) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
        inner ℝ z y / (‖z‖ * ‖y‖)) z (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) =
      1 / (‖x‖ ^ 3 * ‖y‖) *
        (-2 * x i * y i - inner ℝ x y + 3 * inner ℝ x y * x i ^ 2 / ‖x‖ ^ 2) := sorry

/-- **The misprint in [ADW21, (A.1), p. 21]**: the printed
`∂²_{x_i} w = (1/(|x|³|y|))(−3x_iy_i − ⟨x, y⟩ + 3⟨x, y⟩x_i²/|x|²)` fails at `x = y = e₀`
(where `∂²_{x_0} w = 0`); the coefficient is `−2`
(`fderiv_fderiv_inner_div_norm_mul_norm_single`).
The statement as printed is refuted here. -/
theorem equation_A_1_printed (n : ℕ) :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)), x ≠ 0 → y ≠ 0 →
      fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
          inner ℝ z y / (‖z‖ * ‖y‖)) z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) =
        1 / (‖x‖ ^ 3 * ‖y‖) *
          (-3 * x i * y i - inner ℝ x y + 3 * inner ℝ x y * x i ^ 2 / ‖x‖ ^ 2) := sorry

/-- **[ADW21, (A.2), p. 21]**: on `ℝᴺ`, for `x ≠ 0`,
`(∂_{x_i} w)² = (y_i/(|x||y|) − ⟨x, y⟩x_i/(|x|³|y|))²
= (1/(|x||y|)²)(y_i² − 2⟨x, y⟩x_iy_i/|x|² + ⟨x, y⟩²x_i²/|x|⁴)`. -/
theorem equation_A_2 {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => inner ℝ z y / (‖z‖ * ‖y‖)) x
        (EuclideanSpace.single i 1)) ^ 2 =
      (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 ∧
    (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 =
      1 / (‖x‖ * ‖y‖) ^ 2 * (y i ^ 2 - 2 * inner ℝ x y * (x i * y i) / ‖x‖ ^ 2 +
        inner ℝ x y ^ 2 * x i ^ 2 / ‖x‖ ^ 4) := sorry

/-- **[ADW21, Appendix A, p. 21, the first partial derivative]** on `ℝᴺ`: for `x ≠ 0`,
`∂_{x_i}[C_k^λ(w)|x|^ℓ] = 2λC_{k−1}^{λ+1}(w)|x|^ℓ(y_i/(|x||y|) − ⟨x, y⟩x_i/(|x|³|y|))
+ ℓC_k^λ(w)|x|^{ℓ−2}x_i`. -/
theorem appendix_A_n (μ : ℝ) (k ℓ : ℕ) {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
        (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x
        (EuclideanSpace.single i 1) =
      2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) * x i := sorry

/-- **[ADW21, Appendix A, p. 21, the second partial derivative]**, corrected, on `ℝᴺ`: for
`x ≠ 0`, `y ≠ 0`, `∂²_{x_i}[C_k^λ(w)|x|^ℓ]` is the printed display with
`−x_iy_i/(|x|³|y|) − x_iy_i/(|x|³|y|)` for the printed `−x_iy_i/(|x|³|y|) − 2x_iy_i/(|x|³|y|)`:
`2λ(2λ + 2)C_{k−2}^{λ+2}(w)|x|^ℓ(∂_{x_i}w)² + (2λ)ℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}x_i∂_{x_i}w
+ 2λC_{k−1}^{λ+1}(w)|x|^ℓ(−x_iy_i/(|x|³|y|) − x_iy_i/(|x|³|y|) − ⟨x, y⟩/(|x|³|y|)
+ 3⟨x, y⟩x_i²/(|x|⁵|y|)) + 2λℓC_{k−1}^{λ+1}(w)|x|^{ℓ−2}x_i∂_{x_i}w
+ C_k^λ(w)ℓ(ℓ − 2)|x|^{ℓ−4}x_i² + ℓC_k^λ(w)|x|^{ℓ−2}`. -/
theorem appendix_A_o (μ : ℝ) (k ℓ : ℕ) {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hy : y ≠ 0) (i : Fin n) :
    fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
        (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) z
          (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
        2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (-(x i * y i) / (‖x‖ ^ 3 * ‖y‖) - x i * y i / (‖x‖ ^ 3 * ‖y‖) -
            inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) + 3 * inner ℝ x y * x i ^ 2 / (‖x‖ ^ 5 * ‖y‖)) +
        2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
          (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
        (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ℓ * (ℓ - 2) *
          ‖x‖ ^ ((ℓ : ℤ) - 4) * x i ^ 2 +
        ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) := sorry

/-- **The misprint in the second partial derivative of [ADW21, Appendix A, p. 21]**: with the
printed `−x_iy_i/(|x|³|y|) − 2x_iy_i/(|x|³|y|)` the display fails at `x = y = e₀`, `λ = 1`,
`k = 1`, `ℓ = 0` (where `∂²_{x_0}[C_1^1(w)] = 0` and the printed right side is `−2`).
The statement as printed is refuted here. -/
theorem appendix_A_printed_b (n : ℕ) :
    ¬ ∀ (μ : ℝ) (k ℓ : ℕ) (x y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)),
      x ≠ 0 → y ≠ 0 →
      fderiv ℝ (fun z => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
          (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) z
            (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
        2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) ^ 2 +
          2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
            (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
          2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (-(x i * y i) / (‖x‖ ^ 3 * ‖y‖) - 2 * (x i * y i) / (‖x‖ ^ 3 * ‖y‖) -
              inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) + 3 * inner ℝ x y * x i ^ 2 / (‖x‖ ^ 5 * ‖y‖)) +
          2 * μ * ℓ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) * x i *
            (y i / (‖x‖ * ‖y‖) - inner ℝ x y / (‖x‖ ^ 3 * ‖y‖) * x i) +
          (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ℓ * (ℓ - 2) *
            ‖x‖ ^ ((ℓ : ℤ) - 4) * x i ^ 2 +
          ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
            ‖x‖ ^ ((ℓ : ℤ) - 2) := sorry

/-- **[ADW21, Appendix A, p. 22, first line of the first display]**, corrected: summing the second
partial derivatives,
`Δₓ[C_k^λ(w)|x|^ℓ] = NℓC_k^λ(w)|x|^{ℓ−2} + ℓ(ℓ − 2)C_k^λ(w)|x|^{ℓ−2}
+ 2λC_{k−1}^{λ+1}(w)|x|^{ℓ−2}(⟨x, y⟩/(|x||y|))(1 − N)
+ 2λ(2λ + 2)C_{k−2}^{λ+2}(w)|x|^ℓ(1/|x|² − ⟨x, y⟩²/(|x|⁴|y|²))`; the source prints `|x|^ℓ` for
`|x|^{ℓ−2}` in the third term (`not_forall_laplacian_gegenbauer_mul_norm_pow_printed`). -/
theorem appendix_A_p [FiniteDimensional ℝ E] (μ : ℝ) (k ℓ : ℕ) {x y : E} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Δ (fun z : E => (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
      Module.finrank ℝ E * ℓ * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) +
        ℓ * (ℓ - 2) * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          ‖x‖ ^ ((ℓ : ℤ) - 2) +
        2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ((ℓ : ℤ) - 2) *
          (inner ℝ x y / (‖x‖ * ‖y‖)) * (1 - Module.finrank ℝ E) +
        2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
          (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
          (1 / ‖x‖ ^ 2 - inner ℝ x y ^ 2 / (‖x‖ ^ 4 * ‖y‖ ^ 2)) := sorry

/-- **The misprint in the first line of the Laplacian display of [ADW21, Appendix A, p. 22]**:
with the printed factor `|x|^ℓ` (for `|x|^{ℓ−2}`) in the third term the line fails on `ℝ²` at
`x = 2e₀`, `y = e₀`, `λ = 1`, `k = 1`, `ℓ = 0`.
The statement as printed is refuted here. -/
theorem appendix_A_printed_c :
    ¬ ∀ (μ : ℝ) (k ℓ : ℕ) (x y : EuclideanSpace ℝ (Fin 2)), x ≠ 0 → y ≠ 0 →
      Δ (fun z : EuclideanSpace ℝ (Fin 2) =>
          (gegenbauerPolynomial μ k).eval (inner ℝ z y / (‖z‖ * ‖y‖)) * ‖z‖ ^ ℓ) x =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) * ℓ *
            (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) * ‖x‖ ^ ((ℓ : ℤ) - 2) +
          ℓ * (ℓ - 2) * (gegenbauerPolynomial μ k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
            ‖x‖ ^ ((ℓ : ℤ) - 2) +
          2 * μ * (if 1 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 1)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (inner ℝ x y / (‖x‖ * ‖y‖)) * (1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) +
          2 * μ * (2 * μ + 2) * (if 2 ≤ k then (gegenbauerPolynomial (μ + 2) (k - 2)).eval
            (inner ℝ x y / (‖x‖ * ‖y‖)) else 0) * ‖x‖ ^ ℓ *
            (1 / ‖x‖ ^ 2 - inner ℝ x y ^ 2 / (‖x‖ ^ 4 * ‖y‖ ^ 2)) := sorry

/-- **`x⁻ᵏ = (xᶜ)ᵏ/|x|^{2k}`** [ADW21, proof of Lemma 4.4, p. 16]: off the origin the slice
function of `z⁻ᵏ`, `k ≥ 1`, is `(x₀ − x)ᵏ/|x|^{2k}`. -/
theorem lemma_4_4_a {k : ℕ} (hk : 0 < k) {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    smoothAxial n (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))) p =
      ((ckNormSq p) ^ k)⁻¹ • ckParavectorConj p ^ k := sorry

/-- **Theorem 1.2 (1), monogenicity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`: `Δʰ (x⁻ᵏ)` is
monogenic on `ℝ^{n+1} ∖ {0}`. -/
theorem theorem_1_2_a (h k : ℕ) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
      (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))) {p | p ≠ 0} := sorry

/-- **Theorem 1.2 (2), monogenicity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`: `𝔎[Δʰ (x⁻ᵏ)]` is
monogenic on `ℝ^{n+1} ∖ {0}`. -/
theorem theorem_1_2_b (h k : ℕ) :
    SmoothCKMonogenicOnNhd (ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
      (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ)))))) {p | p ≠ 0} := sorry

/-- **Theorem 1.2 (3)** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`, `k ≥ 1`:
`𝔎[Δʰ (x⁻ᵏ)] = Δʰ x^{n+k−2}` off the origin. -/
theorem theorem_1_2_c (h : ℕ) {k : ℕ} (hk : 0 < k) :
    EqOn (ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))))
      (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1) (holA fun z => z ^ (2 * h + 1 + k - 2))
        (holB fun z => z ^ (2 * h + 1 + k - 2)))) {p | p ≠ 0} := sorry

/-- **Theorem 1.2 (2), homogeneity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`, `k ≥ 1`:
`𝔎[Δʰ (x⁻ᵏ)]` is homogeneous of degree `k − 1`, `𝔎[Δʰ (x⁻ᵏ)](c x) = c^{k−1} 𝔎[Δʰ (x⁻ᵏ)](x)` for
`c > 0`, `x ≠ 0`. -/
theorem theorem_1_2_d (h : ℕ) {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    {p : ℝ × EuclideanPoint (2 * h + 1)} (hp : p ≠ 0) :
    ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))) (c • p) =
      c ^ (k - 1) • ckInversion (smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ))))) p := sorry

/-- **Theorem 1.2 (1), homogeneity** [ADW21, Theorem 1.2, p. 5], odd `n = 2h + 1`, `k ≥ 1`:
`Δʰ (x⁻ᵏ)` is homogeneous of degree `1 − n − k`, `Δʰ (x⁻ᵏ)(c x) = c^{1−n−k} Δʰ (x⁻ᵏ)(x)` for
`c > 0`, `x ≠ 0`. -/
theorem theorem_1_2_e (h : ℕ) {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    {p : ℝ × EuclideanPoint (2 * h + 1)} (hp : p ≠ 0) :
    smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ)))) (c • p) =
      c ^ (1 - ((2 * h + 1 : ℕ) : ℝ) - k) • smoothCKLaplacian^[h] (smoothAxial (2 * h + 1)
        (holA fun z => z ^ (-(k : ℤ))) (holB fun z => z ^ (-(k : ℤ)))) p := sorry

/-- **`Δ(xF) = xΔF + 2∂ₓF`** [ADW21, proof of Lemma 4.4, p. 16], the case `k = 1` of
`[Δᵏ, x] = 2k ∂ₓ Δ^{k−1}`: on an open `Ω` where the coordinates of `F` are smooth,
`Δ_{n+1}(x F) = x Δ_{n+1} F + 2 ∂ₓ F`, `x = ι p.2` the vector variable. -/
theorem lemma_4_4_b {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) :
    EqOn (smoothCKLaplacian fun q => ιₙ q.2 * F q)
      (fun q => ιₙ q.2 * smoothCKLaplacian F q + (2 : ℝ) • smoothCKSpatialDirac F q) Ω := sorry

/-- **`[Δᵏ, x] = 2k ∂ₓ Δ^{k−1}`** [ADW21, proof of Lemma 4.4, p. 16]: for every `k ∈ ℕ`, on
an open `Ω` where the coordinates of `F` are smooth,
`Δ_{n+1}ᵏ (x F) = x Δ_{n+1}ᵏ F + 2k ∂ₓ Δ_{n+1}^{k−1} F`, with `x = ι p.2` the vector variable and
`∂ₓ` the spatial Dirac operator.  For `k = 0` the last term vanishes (`k − 1` is natural
subtraction). -/
theorem lemma_4_4_c {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ContDiffOn ℝ ∞ (ckCoordinates F) Ω) (k : ℕ) :
    EqOn (smoothCKLaplacian^[k] fun q => ιₙ q.2 * F q)
      (fun q => ιₙ q.2 * smoothCKLaplacian^[k] F q +
        (2 * k : ℝ) • smoothCKSpatialDirac (smoothCKLaplacian^[k - 1] F) q) Ω := sorry

/-- **`xy = x₀y₀ − ⟨x, y⟩ + x₀y + y₀x + x ∧ y`** [ADW21, §1.1, p. 2], with
`x ∧ y = ½(xy − yx)` (`vectorOuter_ι_eq`). -/
theorem section_1_a (p q : ℝ × EuclideanPoint n) :
    ckParavector p * ckParavector q =
      algebraMap ℝ _ (p.1 * q.1 - ∑ i, p.2 i * q.2 i) + p.1 • ιₙ q.2 + q.1 • ιₙ p.2 +
        vectorOuter p.2 (ιₙ q.2) := sorry

/-- **`x ∧ y = 0` iff `x` and `y` are linearly dependent** [ADW21, §1.1, p. 3] (corrected; the
paper prints "independent"). -/
theorem section_1_b (u v : EuclideanPoint n) :
    vectorOuter u (ιₙ v) = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := sorry

/-- **`x ∧ y ∈ ℝ^{n+1}` iff `x ∧ y = 0`** [ADW21, §1.1, p. 3]: the wedge is fixed by the main
involution and has no scalar part. -/
theorem section_1_c (u v : EuclideanPoint n) :
    (∃ p : ℝ × EuclideanPoint n, ckParavector p = vectorOuter u (ιₙ v)) ↔
      vectorOuter u (ιₙ v) = 0 := sorry

/-- The printed form "`x ∧ y = 0` iff `x`, `y` are linearly independent" [ADW21, §1.1, p. 3]
fails (at `x = y = 0`).
The statement as printed is refuted here. -/
theorem section_1_printed :
    ¬ ∀ u v : EuclideanPoint n, vectorOuter u (ιₙ v) = 0 ↔ LinearIndependent ℝ ![u, v] := sorry

/-- **`x x^c = |x|²`** [ADW21, §1.1, p. 3]. -/
theorem section_1_d (p : ℝ × EuclideanPoint n) :
    ckParavector p * cliffordConj (ckParavector p) = algebraMap ℝ _ (ckNormSq p) := sorry

/-- **`x² = x₀² − |x|² + 2x₀x`** [ADW21, §1.1, p. 3]. -/
theorem section_1_e (p : ℝ × EuclideanPoint n) :
    ckParavector p ^ 2 = algebraMap ℝ _ (p.1 ^ 2 - euclideanNormSq p.2) + (2 * p.1) • ιₙ p.2 := sorry

/-- **`x² = −|x|² = −|x^c|² = (x^c)²`** for a vector `x` [ADW21, §1.1, p. 3]. -/
theorem section_1_f (v : EuclideanPoint n) :
    ιₙ v ^ 2 = algebraMap ℝ _ (-euclideanNormSq v) ∧
      algebraMap ℝ (EuclideanCliffordAlgebra n) (-euclideanNormSq v) =
        algebraMap ℝ _ (-euclideanNormSq (-v)) ∧
      algebraMap ℝ (EuclideanCliffordAlgebra n) (-euclideanNormSq (-v)) =
        cliffordConj (ιₙ v) ^ 2 := sorry

/-- **`x^{−1} = x^c/|x|²`** for a nonzero paravector [ADW21, §1.1, p. 3]: `x` is a unit with
two-sided inverse `x^c/|x|²`. -/
theorem section_1_g {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    IsUnit (ckParavector p) := sorry

/-- **`(xy^c)₀ = x₀y₀ + ⟨x, y⟩ = ⟨x, y⟩_{n+1}`** [ADW21, §1.1, p. 3]. -/
theorem section_1_h (p q : ℝ × EuclideanPoint n) :
    cliffordScalarCoord n (ckParavector p * ckParavectorConj q) =
      p.1 * q.1 + ∑ i, p.2 i * q.2 i := sorry

/-- **`(xy^{−1})₀ = (x₀y₀ + ⟨x, y⟩)/|y|² = ⟨x, y⟩_{n+1}/|y|²`** [ADW21, §1.1, p. 3], `y ≠ 0`. -/
theorem section_1_i (p : ℝ × EuclideanPoint n) {q : ℝ × EuclideanPoint n} (hq : q ≠ 0) :
    cliffordScalarCoord n (ckParavector p * Ring.inverse (ckParavector q)) =
      (p.1 * q.1 + ∑ i, p.2 i * q.2 i) / ckNormSq q := sorry

/-- **`(xy^c)₀ = ⟨x, y⟩`** [ADW21, §1.1, p. 3]. -/
theorem section_1_j (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordScalarCoord n (paravectorMulConj x y) = inner ℝ x y := sorry

/-- **`(xy^c)^c = y x^c`** [ADW21, Appendix B, p. 23]. -/
theorem appendix_B_a (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordConj (paravectorMulConj x y) = paravectorMulConj y x := sorry

/-- **`q^{k+2} = (|x||y|)^{k+1} C¹_{k+1}(w) q − |x|²|y|² (|x||y|)ᵏ C¹_k(w)`**: the powers of `q`
are `A_p q + B_p` with `A_p = (|x||y|)^{p−1} C¹_{p−1}(w)`, `B_p = −|x|²|y|² A_{p−1}`
[ADW21, Lemma B.3, p. 26]. -/
theorem lemma_B_3_a (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorMulConj x y ^ (k + 2) =
      solidGegenbauer 1 (k + 1) x y • paravectorMulConj x y -
        (‖x‖ ^ 2 * ‖y‖ ^ 2 * solidGegenbauer 1 k x y) • 1 := sorry

/-- **`(q^p)₀ = (|x||y|)^p T_p(w)`** for all `p`, `w = ⟨x, y⟩/(|x||y|)`: twice the planar zonal
harmonic `Z_p^0` of [ADW21, (1.14), p. 6] in the two-point form, in every dimension. -/
theorem equation_1_14_d (x y : EuclideanSpace ℝ (Fin (n + 1))) (p : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ p) = solidChebyshev p x y := sorry

/-- **`(xy^c)^{−1} = y x^c/(|x|²|y|²)`** [ADW21, Appendix B, p. 26]. -/
theorem appendix_B_b {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) :
    Ring.inverse (paravectorMulConj x y) = (‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹ • paravectorMulConj y x := sorry

/-- **`xy^{−1} = xy^c/|y|²`** for `y ≠ 0` [ADW21, §1.1, p. 3]. -/
theorem section_1_k (x : EuclideanSpace ℝ (Fin (n + 1))) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ≠ 0) :
    ckParavector (ckSpaceEquiv n x) * Ring.inverse (ckParavector (ckSpaceEquiv n y)) =
      (‖y‖ ^ 2)⁻¹ • paravectorMulConj x y := sorry

/-- **`((xy^{−1})^{−k})₀ = |y|^{2k} ((xy^c)^{−k})₀`** [ADW21, §5, p. 19], for `y ≠ 0`. -/
theorem section_5_b (x : EuclideanSpace ℝ (Fin (n + 1))) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ≠ 0) (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (ckParavector (ckSpaceEquiv n x) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k) =
      ‖y‖ ^ (2 * k) * cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ k) := sorry

/-- **The chain (1.17)** of [ADW21, §1.3, p. 7], in every dimension, for `x, y ≠ 0` and with the
inversion `x ↦ x/|x|²` written out (in dimension `2` it is the Kelvin transform `K`):
`((x' y^{−1})^{−k})₀ = |y|^{2k} ((x' y^c)^{−k})₀ = |y|^{2k}|x|^{2k} ((xy^c)^{−k})₀
= |y|^{2k}|x|^{2k} ((yx^c/(|y|²|x|²))^k)₀ = ((yx^c)^k)₀ = (((xy^c)^c)^k)₀ = ((xy^c)^k)₀
= (|x||y|)ᵏ T_k(w)`, `x' = x/|x|²`; the last is `Z_k^0(x, y)/2` in dimension `2`. -/
theorem equation_1_17 {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (ckParavector (ckSpaceEquiv n ((‖x‖ ^ 2)⁻¹ • x)) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k) =
      ‖y‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj ((‖x‖ ^ 2)⁻¹ • x) y) ^ k) ∧
    ‖y‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj ((‖x‖ ^ 2)⁻¹ • x) y) ^ k) =
      ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ k) ∧
    ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ k) =
      ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (((‖y‖ ^ 2 * ‖x‖ ^ 2)⁻¹ • paravectorMulConj y x) ^ k) ∧
    ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (((‖y‖ ^ 2 * ‖x‖ ^ 2)⁻¹ • paravectorMulConj y x) ^ k) =
      cliffordScalarCoord n (paravectorMulConj y x ^ k) ∧
    cliffordScalarCoord n (paravectorMulConj y x ^ k) =
      cliffordScalarCoord n (cliffordConj (paravectorMulConj x y) ^ k) ∧
    cliffordScalarCoord n (cliffordConj (paravectorMulConj x y) ^ k) =
      cliffordScalarCoord n (paravectorMulConj x y ^ k) ∧
    cliffordScalarCoord n (paravectorMulConj x y ^ k) = solidChebyshev k x y := sorry

/-- **The negative powers through the inversion** [ADW21, §1.3, p. 7]: for `x, y ≠ 0`,
`((xy^c)^{−m})₀ = K[((xy^{−1})^m)₀](x)` with `K f(x) = f(x/|x|²)`, the case `k = −m < 0` of
"`((xy^c)^k)₀ = K[((xy^{−1})^{−k})₀]` for every integer `k ≠ 0`" (the case `k > 0` is
`cliffordScalarCoord_inverse_pow_kelvin_chain`). -/
theorem section_1_l {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ m) =
      cliffordScalarCoord n ((ckParavector (ckSpaceEquiv n ((‖x‖ ^ 2)⁻¹ • x)) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ m) := sorry

/-- **(1.16)** of [ADW21, §1.3, p. 7]: for `x = ρ₁e^{iϑ₁}`, `y = ρ₂e^{iϑ₂}` in `ℝ² = ℝ^{1+1}`,
`((xy^c)^k)₀ = (ρ₁ρ₂)ᵏ cos(k(ϑ₁ − ϑ₂)) = (|x||y|)ᵏ T_k(w) = Z_k^0(x, y)/2`. -/
theorem equation_1_16 (ρ₁ ρ₂ θ₁ θ₂ : ℝ) (k : ℕ) :
    cliffordScalarCoord 1 (paravectorMulConj
        (WithLp.toLp 2 ![ρ₁ * Real.cos θ₁, ρ₁ * Real.sin θ₁])
        (WithLp.toLp 2 ![ρ₂ * Real.cos θ₂, ρ₂ * Real.sin θ₂]) ^ k) =
      (ρ₁ * ρ₂) ^ k * Real.cos (k * (θ₁ - θ₂)) ∧
    (ρ₁ * ρ₂) ^ k * Real.cos (k * (θ₁ - θ₂)) =
      solidChebyshev k (WithLp.toLp 2 ![ρ₁ * Real.cos θ₁, ρ₁ * Real.sin θ₁] :
        EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![ρ₂ * Real.cos θ₂, ρ₂ * Real.sin θ₂]) := sorry

/-- **Lemma B.3** of [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`(xy^c)^{k+2} = xy^c Z¹_{k+1}(x, y)/(k + 2) − |x|²|y|² Z¹_k(x, y)/(k + 1)`, with
`Z¹_k = (k + 1) (|x||y|)ᵏ C¹_k(w)` (`solidZonal 1`).  At `k = 0` the printed formula needs
`Z¹_{−1} = 0` and reads `xy^c = xy^c`. -/
theorem lemma_B_3_b (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorMulConj x y ^ (k + 2) =
      (((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y) • paravectorMulConj x y -
        (‖x‖ ^ 2 * ‖y‖ ^ 2 / ((k : ℝ) + 1) * solidZonal 1 k x y) • 1 := sorry

/-- **Lemma B.3, second form** [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`(xy^c)^{k+2} = (xy^c C¹_{k+1}(w) − |x||y| C¹_k(w)) (|x||y|)^{k+1}`. -/
theorem lemma_B_3_c (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorMulConj x y ^ (k + 2) =
      ((gegenbauerPolynomial 1 (k + 1)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (‖x‖ * ‖y‖) ^ (k + 1)) • paravectorMulConj x y -
        (‖x‖ * ‖y‖ * (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (‖x‖ * ‖y‖) ^ (k + 1)) • 1 := sorry

/-- **The spherical value is the scalar part**: `((xy^c)^k)°_s = ((xy^c)^k)₀`
[ADW21, Appendix B, p. 23]. -/
theorem appendix_B_c (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorSphericalValue x y k =
      algebraMap ℝ _ (cliffordScalarCoord n (paravectorMulConj x y ^ k)) := sorry

/-- **Lemma B.1** of [ADW21, p. 23]: `((xy^c)^{k+1})'_s = Z¹_k(x, y)/(k + 1)`, where
`Z¹_k(x, y) = (k + 1) C¹_k(w) (|x||y|)ᵏ` (`solidZonal 1`), in every dimension, wherever
`xy^c − yx^c` is invertible. -/
theorem lemma_B_1_a {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    paravectorSphericalDerivative x y (k + 1) =
      algebraMap ℝ _ (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x y) := sorry

/-- **(B.1)** of [ADW21, Appendix B, p. 23]: `(xy^c)^k = ((xy^c)^k)°_s + (xy^c)_v ((xy^c)^k)'_s`,
`(xy^c)_v = xy^c − (xy^c)₀` the non-real part of `xy^c`. -/
theorem equation_B_1 {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    paravectorMulConj x y ^ k =
      paravectorSphericalValue x y k +
        (paravectorMulConj x y -
            algebraMap ℝ _ (cliffordScalarCoord n (paravectorMulConj x y))) *
          paravectorSphericalDerivative x y k := sorry

/-- **Lemma B.2, (B.2)** of [ADW21, p. 25]:
`((xy^c)^k)₀ = ((xy^c)^{k+1})'_s − ⟨x, y⟩((xy^c)^k)'_s`, wherever `xy^c − yx^c` is invertible. -/
theorem lemma_B_2_a {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    algebraMap ℝ _ (cliffordScalarCoord n (paravectorMulConj x y ^ k)) =
      paravectorSphericalDerivative x y (k + 1) -
        inner ℝ x y • paravectorSphericalDerivative x y k := sorry

/-- **The display after Lemma B.2** [ADW21, p. 26], `k ≥ 1` (written `k + 1`), for all `x`, `y`:
`((xy^c)^{k+1})₀ = Z¹_{k+1}(x, y)/(k + 2) − ⟨x, y⟩ Z¹_k(x, y)/(k + 1)`. -/
theorem lemma_B_2_b (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ (k + 1)) =
      ((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y -
        inner ℝ x y * (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x y) := sorry

/-- **The second display after Lemma B.2** [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`((xy^c)^{k+1})₀ = (C¹_{k+1}(w) − w C¹_k(w)) (|x||y|)^{k+1}`, `w = ⟨x, y⟩/(|x||y|)`. -/
theorem lemma_B_2_c (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ (k + 1)) =
      ((gegenbauerPolynomial 1 (k + 1)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) -
          inner ℝ x y / (‖x‖ * ‖y‖) *
            (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) *
        (‖x‖ * ‖y‖) ^ (k + 1) := sorry

/-- **The coefficient identity of the proof of Lemma B.1** [ADW21, p. 25]: for `r ≤ ⌊k/2⌋`,
`∑_{ℓ=0}^{⌊k/2⌋−r} C(k+1, 2(r+ℓ)+1) C(r+ℓ, ℓ) = 2^{k−2r} C(k−r, r)`.  The paper evaluates it with
Gauss's hypergeometric theorem; here it is the coefficient of `Xʳ` in
`∑_m C(k+1, 2m+1)(1 + X)^m`, computed from the recurrence `O_{n+2} = 2O_{n+1} + X O_n`. -/
theorem lemma_B_1_b {k r : ℕ} (hr : r ≤ k / 2) :
    ∑ ℓ ∈ Finset.range (k / 2 - r + 1), (k + 1).choose (2 * (r + ℓ) + 1) * (r + ℓ).choose ℓ =
      2 ^ (k - 2 * r) * (k - r).choose r := sorry

/-- **`ℝ^{n+1} ⊆ Q`** for `n ≥ 1` [ADW21, §1.1, p. 3]: `x₀ + x = x₀ + |x| (x/|x|)`. -/
theorem section_1_m (hn : 1 ≤ n) :
    Set.range (ckParavector (n := n)) ⊆ cliffordQuadraticCone n := sorry

/-- **`Q = ℝ_n` for `n = 1, 2`** [ADW21, §1.1, p. 3]: `z = [z]₀ + w`, `w^c = −w`, and `w w^c` is
self-conjugate, hence real. -/
theorem section_1_n (h1 : 1 ≤ n) (h2 : n ≤ 2) :
    cliffordQuadraticCone n = Set.univ := sorry

/-- **Equality `ℝ^{n+1} = Q` holds only for `n = 1`** [ADW21, §1.1, p. 3] (`n ≥ 1`). -/
theorem section_1_o (hn : 1 ≤ n) :
    Set.range (ckParavector (n := n)) = cliffordQuadraticCone n ↔ n = 1 := sorry

/-- **`ℝ^{n+1} ⊊ Q`** for `n ≥ 2` [ADW21, §1.1, p. 3], witness `e₁e₂`. -/
theorem section_1_p (hn : 2 ≤ n) :
    Set.range (ckParavector (n := n)) ⊂ cliffordQuadraticCone n := sorry

/-- **`Q ⊊ ℝ_n`** for `n ≥ 3` [ADW21, §1.1, p. 3], witness `e₁e₂e₃`. -/
theorem section_1_q (hn : 3 ≤ n) :
    cliffordQuadraticCone n ⊂ Set.univ := sorry

/-- **The splitting property** [ADW21, §4, p. 15], corrected: for every `J ∈ S` there are
`h = 2^{n−1} − 1` elements `J₁, …, J_h ∈ ℝ_n` such that `{1, J, J₁, JJ₁, …, J_h, JJ_h}` is a real
basis of `ℝ_n`.  The paper prints `J_ℓ ∈ Q`, false for `n = 4`
(`not_forall_exists_splittingFamily_basis_mem_cone_printed`). -/
theorem section_4 {J : EuclideanCliffordAlgebra n} (hJ : J ∈ cliffordImaginaryUnits n) :
    ∃ Js : Fin (2 ^ (n - 1) - 1) → EuclideanCliffordAlgebra n,
      ∃ b : Module.Basis (Fin (2 ^ (n - 1) - 1 + 1) × Fin 2) ℝ (EuclideanCliffordAlgebra n),
        ⇑b = splittingFamily J Js := sorry

/-- **The splitting property with `J_ℓ ∈ Q` fails** [ADW21, §4, p. 15]: for `n = 4` and
`J = e₁ ∈ S` there are no `J₁, …, J₇ ∈ Q` making `{1, J, J₁, JJ₁, …, J₇, JJ₇}` a real basis of
`ℝ₄`.  The functional `u ↦ [e₂e₃e₄ u]₀` vanishes on the whole family but not on `ℝ₄`.
The statement as printed is refuted here. -/
theorem section_4_printed :
    ¬ ∀ J ∈ cliffordImaginaryUnits 4,
      ∃ Js : Fin (2 ^ (4 - 1) - 1) → EuclideanCliffordAlgebra 4,
        (∀ ℓ, Js ℓ ∈ cliffordQuadraticCone 4) ∧
        ∃ b : Module.Basis (Fin (2 ^ (4 - 1) - 1 + 1) × Fin 2) ℝ (EuclideanCliffordAlgebra 4),
          ⇑b = splittingFamily J Js := sorry

/-- **(4.1)** [ADW21, (4.1), p. 16], from the source's [27, Corollary 3.3 (a)]: for `f` slice
regular on `Ω_D`,
`D̄f = (1 − n) f'_s` on `Ω_D`, the axis included (with `f'_s` extended to it), every `n`. -/
theorem equation_4_1_a {D : Set ℂ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKDirac f) (fun p => (1 - (n : ℝ)) • sphericalDerivative f p)
      (axialSliceDomain D) := sorry

/-- **`∂_{x₀} f'_s = (∂f/∂x₀)'_s`** [ADW21, the display before (4.3), p. 17] on `Ω_D`, for `f`
slice regular; `∂f/∂x₀ = ∂_c f` is the slice derivative. -/
theorem equation_4_3_a {D : Set ℂ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKTimeDerivative (sphericalDerivative f))
      (sphericalDerivative (smoothCKTimeDerivative f)) (axialSliceDomain D) := sorry

/-- **(4.3)** [ADW21, (4.3), p. 17], from the source's [27, Theorem 4.6 (c)]: for `f` slice
regular on `Ω_D`,
`Δ f°_s = (1 − n) (∂_c f)'_s` on `Ω_D`, every `n`, with `∂_c f = ∂f/∂x₀`. -/
theorem equation_4_3_b {D : Set ℂ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian (sphericalValue f))
      (fun p => (1 - (n : ℝ)) • sphericalDerivative (smoothCKTimeDerivative f) p)
      (axialSliceDomain D) := sorry

/-- **`∂_c xᵏ = k xᵏ⁻¹`** [ADW21, p. 17]: the slice derivative `∂/∂x₀` of the paravector power
`xᵏ`, the slice function of `zᵏ` (`smoothAxial_holA_holB_pow`). -/
theorem page_17_a (k : ℕ) :
    smoothCKTimeDerivative (fun p : ℝ × EuclideanPoint n => ckParavector p ^ k) =
      fun p => k • ckParavector p ^ (k - 1) := sorry

/-- Composing (4.1) with `Δʲ`: `Δʲ D̄f = Δʲ ((1 − n) f'_s)` on `Ω_D` [ADW21, (4.2), p. 16],
any `n`. -/
theorem equation_4_1_b {n : ℕ} {D : Set ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) (j : ℕ) :
    EqOn (smoothCKLaplacian^[j] (smoothCKDirac f))
      (smoothCKLaplacian^[j] fun p => (1 - (n : ℝ)) • sphericalDerivative f p)
      (axialSliceDomain D) := sorry

/-- **Lemma 4.4 (1)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δ^{(n−1)/2} f` is monogenic, `D̄ Δᵐ f = 0`, on `Ω_D`. -/
theorem lemma_4_4_d (m : ℕ) {D : Set ℂ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] f) (axialSliceDomain D) := sorry

/-- **Lemma 4.4 (2)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δ^{(n−1)/2} f` is harmonic, `Δ^{m+1} f = 0` on `Ω_D`. -/
theorem lemma_4_4_e (m : ℕ) {D : Set ℂ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m + 1] f) 0 (axialSliceDomain D) := sorry

/-- **Lemma 4.4 (3)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δ^{(n−1)/2} f°_s` is harmonic, `Δ^{m+1} f°_s = 0` on `Ω_D`. -/
theorem lemma_4_4_f (m : ℕ) {D : Set ℂ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m + 1] (sphericalValue f)) 0 (axialSliceDomain D) := sorry

/-- **Lemma 4.4 (4)** [ADW21, p. 16], odd `n = 2m + 1 ≥ 2`: for `f` slice regular on `Ω_D`,
`Δ^{(n−3)/2} f'_s` is harmonic, `Δᵐ f'_s = 0` on `Ω_D`, the axis included. -/
theorem lemma_4_4_g (m : ℕ) {D : Set ℂ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hn : 2 ≤ 2 * m + 1) (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m] (sphericalDerivative f)) 0 (axialSliceDomain D) := sorry

/-- **(4.2)** [ADW21, p. 16], odd `n = 2m + 1`: for `f` slice regular on `Ω_D`,
`Δᵐ D̄f = Δᵐ ((1 − n) f'_s) = 0` on `Ω_D`. -/
theorem equation_4_2 (m : ℕ) {D : Set ℂ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKLaplacian^[m] (smoothCKDirac f)) 0 (axialSliceDomain D) := sorry

/-- **`[Δᵐ, D̄] f = 0`** [ADW21, (1.1) and (4.2), p. 16], odd `n = 2m + 1`: for `f` slice regular
on `Ω_D`, `D̄ Δᵐ f = Δᵐ D̄ f` on `Ω_D`, both sides vanishing. -/
theorem equation_1_1 (m : ℕ) {D : Set ℂ}
    {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hf : IsSliceRegularOn f D) :
    EqOn (smoothCKDirac (smoothCKLaplacian^[m] f)) (smoothCKLaplacian^[m] (smoothCKDirac f))
      (axialSliceDomain D) := sorry

/-- **Slice regular = slice monogenic** [ADW21, Definition 1.1, p. 4; DDG23, Theorem 2.6, p. 6]:
on `Ω_D`, `D` open, connected, symmetric and meeting `ℝ`, `n ≥ 1` (a unit vector `η₀` exists). -/
theorem definition_1_1 {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D) (η₀ : unitSphere n)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} :
    IsSliceRegularOn f D ↔ IsSliceMonogenicOn f (axialSliceDomain D) := sorry

/-- **`f(x₀ + x) = f°_s(x₀ + x) + x f'_s(x₀ + x)`** [ADW21, p. 15], at every point. -/
theorem page_15_a (f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (p : ℝ × EuclideanPoint n) :
    f p = sphericalValue f p + ιₙ p.2 * sphericalDerivative f p := sorry

/-- **`f°_s = I(F₁)`** [ADW21, Definition 4.1, p. 15]: for `f = I(F)` on `Ω_D`,
`f°_s(x₀ + x) = ∑_A Re F_A(x₀ + i|x|) e_A`. -/
theorem definition_4_1_a {D : Set ℂ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) :
    sphericalValue f p = ∑ A, (F A ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).re •
      euclideanCliffordBasis n A := sorry

/-- **`f'_s = I(F₂/Im z)`** off the real axis [ADW21, Definition 4.1, p. 15]: for `f = I(F)` on
`Ω_D`, `f'_s(x₀ + x) = ∑_A (Im F_A(x₀ + i|x|)/|x|) e_A`. -/
theorem definition_4_1_b {D : Set ℂ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (hp2 : p.2 ≠ 0) :
    sphericalDerivative f p = ∑ A, ((F A ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I)).im /
      euclideanNorm p.2) • euclideanCliffordBasis n A := sorry

/-- **The spherical derivative across the axis** [ADW21, Definition 4.1 and the remark after it,
p. 15]: on `Ω_D`, axis included, `f'_s = ∑_A b_A(x₀, |x|²) e_A` with `b_A = holB F_A` smooth
across the axis (`contDiffOn_holA_holB`); on the axis `∂f/∂x₀ = ∑_A b_A(x₀, 0) e_A`. -/
theorem definition_4_1_c {D : Set ℂ} {F : Finset (Fin n) → ℂ → ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) :
    sphericalDerivative f p =
      ∑ A, holB (F A) (p.1, euclideanNormSq p.2) • euclideanCliffordBasis n A := sorry

/-- **The spherical derivative extends smoothly across the axis** [ADW21, p. 15]: with its value
`∂f/∂x₀` on the axis it is smooth on `Ω_D`. -/
theorem page_15_b {D : Set ℂ} {F : Finset (Fin n) → ℂ → ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) :
    ContDiffOn ℝ ∞ (ckCoordinates (sphericalDerivative f)) (axialSliceDomain D) := sorry

/-- **The spherical value is constant on the spheres `{α + Jβ : J ∈ S}`** [ADW21, p. 15]. -/
theorem page_15_c {D : Set ℂ} {F : Finset (Fin n) → ℂ → ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p q : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (hq : q ∈ axialSliceDomain D) (h₁ : p.1 = q.1)
    (h₂ : euclideanNorm p.2 = euclideanNorm q.2) : sphericalValue f p = sphericalValue f q := sorry

/-- **The spherical derivative is constant on the spheres `{α + Jβ : J ∈ S}`** [ADW21, p. 15],
the axis included. -/
theorem page_15_d {D : Set ℂ} {F : Finset (Fin n) → ℂ → ℂ}
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : IsHolomorphicStem F D)
    (hf : EqOn f (sliceFunction F) (axialSliceDomain D)) {p q : ℝ × EuclideanPoint n}
    (hp : p ∈ axialSliceDomain D) (hq : q ∈ axialSliceDomain D) (h₁ : p.1 = q.1)
    (h₂ : euclideanNorm p.2 = euclideanNorm q.2) :
    sphericalDerivative f p = sphericalDerivative f q := sorry

/-- **Remark 4.2** [ADW21, p. 15]: the spherical value of a slice preserving function is its
real part, `f°_s = (f)₀`, on `Ω_D`. -/
theorem remark_4_2 {D : Set ℂ} {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : IsSlicePreservingOn f D) {p : ℝ × EuclideanPoint n} (hp : p ∈ axialSliceDomain D) :
    sphericalValue f p = cliffordScalarCoord n (f p) • 1 := sorry

/-- **The Splitting Lemma** [ADW21, Lemma 4.3, p. 15], for any real basis `(b_ℓ)` of `ℝₙ`: the
map `(f_ℓ)_ℓ ↦ ∑_ℓ f_ℓ b_ℓ` from `S_R(Ω_D)^{2ⁿ}` to `S(Ω_D)` is bijective. -/
theorem lemma_4_3_a {D : Set ℂ} {ι : Type u_1} [Fintype ι]
    (b : Module.Basis ι ℝ (EuclideanCliffordAlgebra n)) :
    Function.Bijective fun g : ι → slicePreservingFunctions (n := n) D =>
      (⟨splittingMap b g, splittingMap_mem b g⟩ : sliceRegularFunctions (n := n) D) := sorry

/-- **The Splitting Lemma for a splitting basis** [ADW21, Lemma 4.3, p. 15]: for `J ∈ S` and
`J₀, …, J_h` with `{J_ℓ, J J_ℓ}_ℓ` a real basis of `ℝₙ` (so `h + 1 = 2ⁿ⁻¹`), the map
`(f_{1,ℓ}, f_{2,ℓ})_ℓ ↦ ∑_ℓ (f_{1,ℓ} J_ℓ + f_{2,ℓ} J J_ℓ)` from `S_R(Ω_D)^{2ⁿ}` to `S(Ω_D)` is
bijective. The source's `J₀ = 1` is not needed. -/
theorem lemma_4_3_b {D : Set ℂ} (J : unitSphere n) {h : ℕ}
    (Jl : Fin (h + 1) → EuclideanCliffordAlgebra n)
    (b : Module.Basis (Fin (h + 1) × Fin 2) ℝ (EuclideanCliffordAlgebra n))
    (hb₀ : ∀ ℓ, b (ℓ, 0) = Jl ℓ) (hb₁ : ∀ ℓ, b (ℓ, 1) = sliceUnit J * Jl ℓ) :
    Function.Bijective fun g : Fin (h + 1) → Fin 2 → slicePreservingFunctions (n := n) D =>
      (⟨fun p => ∑ ℓ, ((g ℓ 0).1 p * Jl ℓ + (g ℓ 1).1 p * (sliceUnit J * Jl ℓ)),
        splittingBasis_sum J Jl b hb₀ hb₁ g ▸ splittingMap_mem b fun x => g x.1 x.2⟩ :
        sliceRegularFunctions (n := n) D) := sorry

/-- **Theorem 4.5** [ADW21, Theorem 4.5, (4.5), p. 18]: for `n = 2m + 1`, `m ≥ 1`, and all
paravectors `x, y ∈ ℝ^{n+1}`, `(Δ_y Δ_x)^m ((xy^c)^{k+2m})₀ = ½ β̂_k^m Z_k^m(x, y)` with `β̂` of
(3.2) (the printed (4.5) writes `β̃`, the text `β̂`). -/
theorem theorem_4_5 {m : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    (laplacianXY^[m] (fun x y => cliffordScalarCoord n (paravectorMulConj x y ^ (k + 2 * m)))) x y =
      1 / 2 * ((-1) ^ m * 4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 *
        Real.Gamma (k + 2 * m + 1) / ((k + m) * Real.Gamma (k + m + 1))) * solidZonal m k x y := sorry

/-- **Remark 4.6** [ADW21, Remark 4.6, p. 18]: for `n = 2m + 1`, `m ≥ 1`,
`Δ_x^m (x^{k+2m})₀ = ½ (−1)^m 4^m (k + 2m)/(k + m) (m!)² Z_k^m(x, 1)`. -/
theorem remark_4_6_a {m : ℕ} (hn : n = 2 * m + 1) (hm : 1 ≤ m) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (laplacian^[m] (fun x => cliffordScalarCoord n (ckParavector (ckSpaceEquiv n x) ^ (k + 2 * m))))
        x =
      1 / 2 * ((-1) ^ m * 4 ^ m * ((k + 2 * m) / (k + m)) * (m ! : ℝ) ^ 2) *
        solidZonal m k x (EuclideanSpace.single 0 1) := sorry

/-- **Remark 4.6 at `m = 1`** [ADW21, Remark 4.6 and the end of (4.4), pp. 17–18]: in `ℝ⁴`,
`Δ (x^{k+2})₀ = −2 (k + 2)/(k + 1) Z_k^1(x, 1)`. -/
theorem remark_4_6_b (k : ℕ) (x : EuclideanSpace ℝ (Fin (3 + 1))) :
    Δ (fun x => cliffordScalarCoord 3 (ckParavector (ckSpaceEquiv 3 x) ^ (k + 2))) x =
      -2 * ((k + 2) / (k + 1)) * solidZonal 1 k x (EuclideanSpace.single 0 1) := sorry

/-- `xᵏ` is slice preserving on `ℝ^{n+1}`: the slice function of `zᵏ` [ADW21, §1.1.2, p. 4]. -/
theorem section_1_r (k : ℕ) :
    IsSlicePreservingOn (fun p : ℝ × EuclideanPoint n => ckParavector p ^ k) univ := sorry

/-- **`(x^{k+1})'_s = (|x|)ᵏ C¹_k(x₀/|x|)`**, `= Z^1_k(x, 1)/(k + 1)`, on all of `ℝ^{n+1}`, the axis
included [ADW21, p. 17, and Lemma B.1 at `y = 1`, p. 23]. -/
theorem page_17_b (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    sphericalDerivative (fun q => ckParavector q ^ (k + 1)) (ckSpaceEquiv n x) =
      solidGegenbauer 1 k x (EuclideanSpace.single 0 1) • 1 := sorry

/-- **Perotti's (1)** [ADW21, p. 17], `k ≥ 1` (written `k + 1`), every `n`:
`k (xᵏ)'_s = Z^1_{k−1}(x, 1)`. -/
theorem page_17_c (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ((k : ℝ) + 1) • sphericalDerivative (fun q => ckParavector q ^ (k + 1)) (ckSpaceEquiv n x) =
      solidZonal 1 k x (EuclideanSpace.single 0 1) • 1 := sorry

/-- **(4.4)** of [ADW21, p. 18], corrected, in `ℝ⁴` (`n = 3`) and the slice model:
`Δ_4 (x^{k+2})₀ = Δ_4 (x^{k+2})°_s = −2 (∂_c x^{k+2})'_s = −2(k + 2)(x^{k+1})'_s
= −2 (k + 2)/(k + 1) Z_k^1(x, 1)`, at every point; the printed third member has `(xᵏ)'_s`. -/
theorem equation_4_4 (k : ℕ) (p : ℝ × EuclideanPoint 3) :
    smoothCKLaplacian (fun q => cliffordScalarCoord 3 (ckParavector q ^ (k + 2)) •
        (1 : EuclideanCliffordAlgebra 3)) p =
      smoothCKLaplacian (sphericalValue fun q => ckParavector q ^ (k + 2)) p ∧
    smoothCKLaplacian (sphericalValue fun q => ckParavector q ^ (k + 2)) p =
      (-2 : ℝ) • sphericalDerivative (smoothCKTimeDerivative fun q => ckParavector q ^ (k + 2)) p ∧
    (-2 : ℝ) • sphericalDerivative (smoothCKTimeDerivative fun q => ckParavector q ^ (k + 2)) p =
      (-2 * ((k : ℝ) + 2)) • sphericalDerivative (fun q => ckParavector q ^ (k + 1)) p ∧
    (-2 * ((k : ℝ) + 2)) • sphericalDerivative (fun q => ckParavector q ^ (k + 1)) p =
      (-2 * (((k : ℝ) + 2) / ((k : ℝ) + 1)) *
        solidZonal 1 k ((ckSpaceEquiv 3).symm p) (EuclideanSpace.single 0 1)) • 1 := sorry

/-- **The printed middle of (4.4) is false** [ADW21, (4.4), p. 18]: `−2(∂_c x^{k+2})'_s =
−2(k + 2)(xᵏ)'_s` fails at `k = 0`, where `(x⁰)'_s = 0` but `−2(∂_c x²)'_s = −4`.
The statement as printed is refuted here. -/
theorem equation_4_4_printed :
    ¬ ∀ (k : ℕ) (p : ℝ × EuclideanPoint 3),
      (-2 : ℝ) • sphericalDerivative (smoothCKTimeDerivative fun q => ckParavector q ^ (k + 2)) p =
        (-2 * ((k : ℝ) + 2)) • sphericalDerivative (fun q => ckParavector q ^ k) p := sorry

/-- **Perotti's (2)** [ADW21, p. 17], corrected, `k ≥ 1` (written `k + 1`), every `n`: for
`|y| = 1`, `Z^1_k(x, y) = Z^1_k(xy^{−1}, 1) = Z^1_k(xy^c, 1)`, and, where `xy^c − yx^c` is
invertible, `Z^1_k(xy^c, 1) = (k + 1)[xy^c − yx^c]^{−1}[(xy^c)^{k+1} − (yx^c)^{k+1}]`; the paper
divides by `k + 1`. -/
theorem page_17_d {x y : EuclideanSpace ℝ (Fin (n + 1))} (hy : ‖y‖ = 1)
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    solidZonal 1 k x y = cliffordZonalOne k
        (ckParavector (ckSpaceEquiv n x) * Ring.inverse (ckParavector (ckSpaceEquiv n y))) ∧
    cliffordZonalOne k
        (ckParavector (ckSpaceEquiv n x) * Ring.inverse (ckParavector (ckSpaceEquiv n y))) =
      cliffordZonalOne k (paravectorMulConj x y) ∧
    cliffordZonalOne k (paravectorMulConj x y) • (1 : EuclideanCliffordAlgebra n) =
      ((k : ℝ) + 1) • (Ring.inverse (paravectorMulConj x y - paravectorMulConj y x) *
        (paravectorMulConj x y ^ (k + 1) - paravectorMulConj y x ^ (k + 1))) := sorry

/-- **The printed last member of Perotti's (2) is false** [ADW21, p. 17]: `Z^1_{k−1}(xy^c, 1) =
[xy^c − yx^c]^{−1}[(xy^c)^k − (yx^c)^k]/k` fails in `ℝ⁴` at `k = 2`, `y = 1`, `x = 1 + e₁`
(left `4⟨x, y⟩ = 4`, right `⟨x, y⟩ = 1`).
The statement as printed is refuted here. -/
theorem page_17_printed :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin (3 + 1))), ‖y‖ = 1 →
      IsUnit (paravectorMulConj x y - paravectorMulConj y x) → ∀ k : ℕ,
        cliffordZonalOne k (paravectorMulConj x y) • (1 : EuclideanCliffordAlgebra 3) =
          ((k : ℝ) + 1)⁻¹ • (Ring.inverse (paravectorMulConj x y - paravectorMulConj y x) *
            (paravectorMulConj x y ^ (k + 1) - paravectorMulConj y x ^ (k + 1))) := sorry

/-- **The display in the proof of Lemma B.3** [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`(xy^c)^{k+1} = Z^1_{k+1}(x, y)/(k + 2) − yx^c Z^1_k(x, y)/(k + 1)`, every `n`, all `x`, `y`. -/
theorem lemma_B_3_d (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorMulConj x y ^ (k + 1) =
      (((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y) • 1 -
        (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x y) • paravectorMulConj y x := sorry

/-- **Perotti's (3)** [ADW21, p. 17], `k ≥ 1` (written `k + 1`), every `n`:
`x^{k+1} = Z^1_{k+1}(x, 1)/(k + 2) + (x − 2x₀)/(k + 1) Z^1_k(x, 1)`. -/
theorem page_17_e (k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ckParavector (ckSpaceEquiv n x) ^ (k + 1) =
      (((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x (EuclideanSpace.single 0 1)) • 1 +
        (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x (EuclideanSpace.single 0 1)) •
          (ckParavector (ckSpaceEquiv n x) - (2 * x 0) • 1) := sorry

/-- **`((xy^{−1})^{−k})₀ = |y|^{2k} |x|^{−k}|y|^{−k} T_k(w)`** for `y ≠ 0` and every `x` (both sides
`0` at `x = 0`, `k ≥ 1`) [ADW21, §5, p. 19]. -/
theorem section_5_c (z : EuclideanSpace ℝ (Fin (n + 1))) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ≠ 0) (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (ckParavector (ckSpaceEquiv n z) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k) =
      ‖y‖ ^ (2 * k) * solidChebyshevInv k z y := sorry

/-- **Theorem 5.1, corrected**, odd `n = 2m + 1`, `m ≥ 1` [ADW21, Theorem 5.1, (5.2), p. 20]: for
`x, y ≠ 0` and `k ≥ 1`, `K[Δ^m ((xy^{−1})^{−k})₀](x) = (−4)^m (m!)² k/(2k + n − 1) Z_k^m(x, y)`;
the paper prints the constant `(n − 1)! i^{n−1}`. -/
theorem theorem_5_1_c {m : ℕ} (hn : n = 2 * m + 1) (hm : 0 < m)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ} (hk : 0 < k) :
    realKelvin (laplacian^[m] fun z => cliffordScalarCoord n
        (Ring.inverse (ckParavector (ckSpaceEquiv n z) *
          Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k)) x =
      (-4) ^ m * (m ! : ℝ) ^ 2 * ((k : ℝ) / (2 * k + n - 1)) * solidZonal m k x y := sorry

/-- **The printed Theorem 5.1 is false** [ADW21, Theorem 5.1, (5.2), p. 20]: the constant
`(n − 1)! i^{n−1} k/(2k + n − 1)` fails at `n = 3`, `k = 1`, `x = y = 1`.
The statement as printed is refuted here. -/
theorem theorem_5_1_printed_b :
    ¬ ∀ (x y : EuclideanSpace ℝ (Fin (3 + 1))), x ≠ 0 → y ≠ 0 → ∀ k : ℕ, 0 < k →
      ((realKelvin (laplacian^[1] fun z => cliffordScalarCoord 3
          (Ring.inverse (ckParavector (ckSpaceEquiv 3 z) *
            Ring.inverse (ckParavector (ckSpaceEquiv 3 y))) ^ k)) x : ℝ) : ℂ) =
        (((3 - 1) ! : ℕ) : ℂ) * I ^ (3 - 1) * ((k : ℂ) / (2 * k + 3 - 1)) *
          (solidZonal ((3 - 1) / 2 : ℝ) k x y : ℂ) := sorry

/-- **Remark 5.2 and (1.17)** [ADW21, Remark 5.2, p. 20, and (1.17), p. 7]: in the plane
(`n = 1`, no Laplacian), for `x, y ≠ 0` and `k ≥ 1`,
`K[((xy^{−1})^{−k})₀](x) = k/(2k + 1 − 1) Z_k^0(x, y) = ((xy^c)^k)₀`, `Z_k^0 = 2(|x||y|)ᵏ T_k(w)`,
with `K f(x) = f(x/|x|²)`. -/
theorem remark_5_2 {x y : EuclideanSpace ℝ (Fin (1 + 1))} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    realKelvin (fun z => cliffordScalarCoord 1 (Ring.inverse (ckParavector (ckSpaceEquiv 1 z) *
        Ring.inverse (ckParavector (ckSpaceEquiv 1 y))) ^ k)) x =
      (k : ℝ) / (2 * k + 1 - 1) * (2 * solidChebyshev k x y) ∧
    realKelvin (fun z => cliffordScalarCoord 1 (Ring.inverse (ckParavector (ckSpaceEquiv 1 z) *
        Ring.inverse (ckParavector (ckSpaceEquiv 1 y))) ^ k)) x =
      cliffordScalarCoord 1 (paravectorMulConj x y ^ k) := sorry

/-- **Remark 5.4** [ADW21, Remark 5.4, p. 20]: for `m = 0` (the plane), `η_k^0 = 1` and
`((xy^c)^k)₀ = η_k^0 K[((xy^{−1})^{−k})₀]`, `x, y ≠ 0`, `k ≥ 1`. -/
theorem remark_5_4 {x y : EuclideanSpace ℝ (Fin (1 + 1))} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    cliffordScalarCoord 1 (paravectorMulConj x y ^ k) =
      4 ^ 0 * (k + 2 * 0) * (0 ! : ℝ) * Real.Gamma (k + 2 * 0 + 1) /
          (k * Real.Gamma (k + 0 + 1)) *
        realKelvin (fun z => cliffordScalarCoord 1 (Ring.inverse (ckParavector (ckSpaceEquiv 1 z) *
          Ring.inverse (ckParavector (ckSpaceEquiv 1 y))) ^ k)) x ∧
    4 ^ 0 * (k + 2 * 0) * (0 ! : ℝ) * Real.Gamma (k + 2 * 0 + 1) / (k * Real.Gamma (k + 0 + 1)) =
      1 := sorry

/-- **Theorem 5.3, corrected** [ADW21, Theorem 5.3, p. 20]: for `n = 2m + 1`, `m ≥ 1`, `x, y ≠ 0`,
`k ≥ 1`, `(Δ_y Δ_x)^m ((xy^c)^{k+2m})₀ = η_k^m K[Δ_x^m ((xy^{−1})^{−k})₀]` with
`η_k^m = 4^m (k + 2m) m! Γ(k + 2m + 1)/(k Γ(k + m + 1))`, from Theorem 4.5 and the corrected
Theorem 5.1. -/
theorem theorem_5_3 {m : ℕ} (hn : n = 2 * m + 1) (hm : 0 < m)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) {k : ℕ} (hk : 0 < k) :
    (laplacianXY^[m] (fun x y => cliffordScalarCoord n (paravectorMulConj x y ^ (k + 2 * m)))) x y =
      4 ^ m * (k + 2 * m) * (m ! : ℝ) * Real.Gamma (k + 2 * m + 1) / (k * Real.Gamma (k + m + 1)) *
        realKelvin (laplacian^[m] fun z => cliffordScalarCoord n
          (Ring.inverse (ckParavector (ckSpaceEquiv n z) *
            Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k)) x := sorry

/-- **The printed Theorem 5.3 is false** [ADW21, Theorem 5.3, p. 20]: with the printed
`η_k^m = 4^{2m}(k + 2m)Γ(m + 1)³Γ(k + 2m + 1)/(k (2m)! Γ(k + m + 1))` the identity fails at
`m = 1` (`ℝ⁴`), `k = 1`, `x = y = 1`: the printed `η = 72`, the true `η = 36`.
The statement as printed is refuted here. -/
theorem theorem_5_3_printed :
    ¬ ∀ m : ℕ, 0 < m → ∀ (x y : EuclideanSpace ℝ (Fin (2 * m + 1 + 1))), x ≠ 0 → y ≠ 0 →
      ∀ k : ℕ, 0 < k →
        (laplacianXY^[m] (fun x y => cliffordScalarCoord (2 * m + 1)
            (paravectorMulConj x y ^ (k + 2 * m)))) x y =
          4 ^ (2 * m) * (k + 2 * m) * Real.Gamma (m + 1) ^ 3 * Real.Gamma (k + 2 * m + 1) /
              (k * ((2 * m) ! : ℝ) * Real.Gamma (k + m + 1)) *
            realKelvin (laplacian^[m] fun z => cliffordScalarCoord (2 * m + 1)
              (Ring.inverse (ckParavector (ckSpaceEquiv (2 * m + 1) z) *
                Ring.inverse (ckParavector (ckSpaceEquiv (2 * m + 1) y))) ^ k)) x := sorry

/-- **Remark 5.5, corrected** [ADW21, Remark 5.5, p. 21]: for `n = 2m + 1`, `m ≥ 1`, `|y| = 1`,
`x ≠ 0`, `k ≥ 1`, `Δ_x^m ((xy^c)^{k+2m})₀ = (k + 2m)/k K[Δ^m ((xy^c)^{−k})₀]`; the paper prints
`4^m (k + 2m)(m!)²/(k (2m)!)`. -/
theorem remark_5_5_a {m : ℕ} (hn : n = 2 * m + 1) (hm : 0 < m)
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : ‖y‖ = 1) {k : ℕ} (hk : 0 < k) :
    (laplacian^[m] (fun x => cliffordScalarCoord n (paravectorMulConj x y ^ (k + 2 * m)))) x =
      ((k : ℝ) + 2 * m) / k * realKelvin (laplacian^[m] fun z => cliffordScalarCoord n
        (Ring.inverse (paravectorMulConj z y) ^ k)) x := sorry

/-- **The printed Remark 5.5 is false** [ADW21, Remark 5.5, p. 21]: the coefficient
`4^m (k + 2m)(m!)²/(k (2m)!)` fails at `m = 1`, `k = 1`, `x = y = 1` (printed `6`, true `3`).
The statement as printed is refuted here. -/
theorem remark_5_5_printed_a :
    ¬ ∀ m : ℕ, 0 < m → ∀ (x y : EuclideanSpace ℝ (Fin (2 * m + 1 + 1))), x ≠ 0 → ‖y‖ = 1 →
      ∀ k : ℕ, 0 < k →
        (laplacian^[m] (fun x => cliffordScalarCoord (2 * m + 1)
            (paravectorMulConj x y ^ (k + 2 * m)))) x =
          4 ^ m * ((k : ℝ) + 2 * m) / (k * ((2 * m) ! : ℝ)) * (m ! : ℝ) ^ 2 *
            realKelvin (laplacian^[m] fun z => cliffordScalarCoord (2 * m + 1)
              (Ring.inverse (paravectorMulConj z y) ^ k)) x := sorry

/-- **Remark 5.5 at `m = 1`, `y = 1`, corrected** [ADW21, Remark 5.5, p. 21]: in `ℝ⁴`, for `x ≠ 0`,
`k ≥ 1`, `Δ(x^{k+2})₀ = (k + 2)/k K[Δ(x^{−k})₀]`; the paper prints `2(k + 2)/k`. -/
theorem remark_5_5_b {x : EuclideanSpace ℝ (Fin (3 + 1))} (hx : x ≠ 0) {k : ℕ} (hk : 0 < k) :
    Δ (fun x => cliffordScalarCoord 3 (ckParavector (ckSpaceEquiv 3 x) ^ (k + 2))) x =
      ((k : ℝ) + 2) / k * realKelvin (Δ fun z => cliffordScalarCoord 3
        (Ring.inverse (ckParavector (ckSpaceEquiv 3 z)) ^ k)) x := sorry

/-- **The printed `m = 1` case of Remark 5.5 is false** [ADW21, Remark 5.5, p. 21]:
`Δ(x^{k+2})₀ = 2(k + 2)/k K[Δ(x^{−k})₀]` fails in `ℝ⁴` at `k = 1`, `x = 1`.
The statement as printed is refuted here. -/
theorem remark_5_5_printed_b :
    ¬ ∀ x : EuclideanSpace ℝ (Fin (3 + 1)), x ≠ 0 → ∀ k : ℕ, 0 < k →
      Δ (fun x => cliffordScalarCoord 3 (ckParavector (ckSpaceEquiv 3 x) ^ (k + 2))) x =
        2 * ((k : ℝ) + 2) / k * realKelvin (Δ fun z => cliffordScalarCoord 3
          (Ring.inverse (ckParavector (ckSpaceEquiv 3 z)) ^ k)) x := sorry

end CliffordAnalysis.Comparator.ADW21
