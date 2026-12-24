/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.HarmonicPotentialLowDim
public import ClassicalAnalysis.HalfSpace.UpperHalfPlaneLog

/-!
# The comparator challenge: [BDeBDeS14b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2014LowDimensionalPotentials.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Topology ClassicalAnalysis Set Finset

open scoped ContDiff SchwartzMap LineDeriv Laplacian

namespace CliffordAnalysis.Comparator.BDeBDeS14b

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)
local notation "𝔼₃" => EuclideanSpace ℝ (Fin 3)

/-! ### §3.1: the Cauchy kernel in `ℝ³₊` -/

/-- **[BDeBDeS14b, §3.1], p. 3**: `C_{−1} = ½A_{−1} + ½ē₀B_{−1}`, `A_{−1} = P =
(1/2π)x₀/(x₀² + r²)^{3/2}`, `B_{−1} = Q = −(1/2π)x̲/(x₀² + r²)^{3/2}`, in each coordinate. -/
theorem section_3_1_cauchy_kernel {t : ℝ} (ht : 0 < t) (j : Fin 2) (x : 𝔼₂) :
    chainKernel 2 (-1) ChainCoeff.c (x, t) = (2⁻¹ : ℂ) • chainKernel 2 (-1) ChainCoeff.a (x, t) +
        (2⁻¹ : ℂ) • chainKernel 2 (-1) ChainCoeff.e0b (x, t) ∧
      chainKernelA (-1) (x, t) = ((1 / (2 * Real.pi) * t / (t ^ 2 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ) :
        ℂ) ∧
      chainKernelB (-1) j (x, t) =
        ((-(1 / (2 * Real.pi)) * x j / (t ^ 2 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14b, §3.1], p. 3**: `a_{−1} = δ` and `b_{−1} = H = −(1/2π)Pv ω/r²`, on real test
functions, `Pv ω/r² = U_{−2}`. -/
theorem section_3_1_boundary_values {f : EuclideanPoint 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (j : Fin 2) :
    chainDistA (m := 2) (-1) 0 = TemperedDistribution.delta 0 ∧
      chainDistB (m := 2) (-1) 0 j (testSchwartz hf hcs) =
        (-(1 / (2 * Real.pi)) : ℂ) * (radialFinitePartCoord 2 j (-2) f : ℂ) := sorry

/-- **[BDeBDeS14b, Property 1], p. 4**: `H[a_{−1}] = H[δ] = H = b_{−1}` and
`H[b_{−1}] = H[H] = δ = a_{−1}`. -/
theorem property_1 :
    IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 (-1) 0 ChainCoeff.a) (chainDist 2 (-1) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 (-1) 0 ChainCoeff.b) (chainDist 2 (-1) 0 ChainCoeff.a) := sorry

/-! ### §3.2: the downstream potentials in `ℝ³₊` -/

/-- **[BDeBDeS14b, §3.2], pp. 4–5**: for `k = 1, 2, …`, `C_{−k−1} = D̄C_{−k} = ½A_{−k−1} +
½ē₀B_{−k−1}` is monogenic, `A_{−k−1} = ∂_{x₀}A_{−k} = −∂B_{−k}`, `B_{−k−1} = ∂_{x₀}B_{−k} =
−∂A_{−k}`. -/
theorem section_3_2_downstream (k : ℕ) {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel 2 (-(k : ℤ) - 1) ChainCoeff.c) q =
        chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.c q ∧
      IsMonogenicHS (chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.c) {q | 0 < q.2} ∧
      chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.c q =
        (2⁻¹ : ℂ) • chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.a q +
          (2⁻¹ : ℂ) • chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.e0b q ∧
      ((fderiv ℝ (chainKernel 2 (-(k : ℤ) - 1) ChainCoeff.a) q (0, 1) =
          chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.a q ∧
        -spatialDiracHS (chainKernel 2 (-(k : ℤ) - 1) ChainCoeff.b) q =
          chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.a q) ∧
      (fderiv ℝ (chainKernel 2 (-(k : ℤ) - 1) ChainCoeff.b) q (0, 1) =
          chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.b q ∧
        -spatialDiracHS (chainKernel 2 (-(k : ℤ) - 1) ChainCoeff.a) q =
          chainKernel 2 (-(k : ℤ) - 2) ChainCoeff.b q)) := sorry

/-- **[BDeBDeS14b, §3.2], pp. 4–6**: `A_{−2} = (1/2π)(−2x₀² + r²)/(x₀² + r²)^{5/2}`,
`B_{−2} = (1/2π)3x₀x̲/(x₀² + r²)^{5/2}`, and the explicit `A_{−3}`, `B_{−3}`, `A_{−4}`, `B_{−4}`. -/
theorem section_3_2_explicit {t : ℝ} (ht : 0 < t) (j : Fin 2) (x : 𝔼₂) :
    (chainKernelA (-2) (x, t) =
        ((1 / (2 * Real.pi) * (-2 * t ^ 2 + ‖x‖ ^ 2) / (t ^ 2 + ‖x‖ ^ 2) ^ ((5 : ℝ) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-2) j (x, t) =
        ((1 / (2 * Real.pi) * (3 * t * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ ((5 : ℝ) / 2) : ℝ) : ℂ)) ∧
    (chainKernelA (-3) (x, t) = ((1 / (2 * Real.pi) * (6 * t ^ 3 - 9 * t * ‖x‖ ^ 2) /
        (t ^ 2 + ‖x‖ ^ 2) ^ ((7 : ℝ) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-3) j (x, t) = ((-(1 / (2 * Real.pi)) * ((12 * t ^ 2 - 3 * ‖x‖ ^ 2) * x j) /
        (t ^ 2 + ‖x‖ ^ 2) ^ ((7 : ℝ) / 2) : ℝ) : ℂ)) ∧
    (chainKernelA (-4) (x, t) = ((1 / (2 * Real.pi) * (-24 * t ^ 4 + 72 * t ^ 2 * ‖x‖ ^ 2 -
        9 * ‖x‖ ^ 4) / (t ^ 2 + ‖x‖ ^ 2) ^ ((9 : ℝ) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-4) j (x, t) = ((1 / (2 * Real.pi) * ((60 * t ^ 3 - 45 * t * ‖x‖ ^ 2) * x j) /
        (t ^ 2 + ‖x‖ ^ 2) ^ ((9 : ℝ) / 2) : ℝ) : ℂ)) := sorry

/-- **[BDeBDeS14b, §3.2], p. 5**: `A_{−k} = (−1)^{k+1}(1/2π)(1·3⋯(2k − 1)/((k + 1)⋯(2k)))k!
(r^k/(x₀² + r²)^{k+1/2}) i^k C_k^{−k}(i x₀/r)`, `k ≥ 1`, `x̲ ≠ 0`. -/
theorem section_3_2_gegenbauer_A (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) {x : 𝔼₂}
    (hx : x ≠ 0) :
    chainKernelA (-(k : ℤ)) (x, t) =
      (((-1) ^ (k + 1) * (1 / (2 * Real.pi)) *
        ((2 * k - 1).doubleFactorial / (2 * k).descFactorial k * k.factorial) *
        (‖x‖ ^ k / √(t ^ 2 + ‖x‖ ^ 2) ^ (2 * k + 1)) : ℝ) : ℂ) * Complex.I ^ k *
      ((gegenbauerPolynomial (-(k : ℝ)) k).map (algebraMap ℝ ℂ)).eval
        (Complex.I * (t / ‖x‖ : ℝ)) := sorry

/-- **[BDeBDeS14b, §3.2], p. 5**: `B_{−k} = (−1)^k(1/2π)(3·5⋯(2k − 1)/((k + 2)⋯(2k)))(k − 1)!
(r^{k−1}x̲/(x₀² + r²)^{k+1/2}) i^{k−1} C_{k−1}^{−k}(i x₀/r)`, in each coordinate. -/
theorem section_3_2_gegenbauer_B (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (j : Fin 2)
    {x : 𝔼₂} (hx : x ≠ 0) :
    chainKernelB (-(k : ℤ)) j (x, t) =
      (((-1) ^ k * (1 / (2 * Real.pi)) * ((2 * k - 1).doubleFactorial /
        (2 * k).descFactorial (k - 1) * (k - 1).factorial) * (‖x‖ ^ (k - 1) * x j / √(t ^ 2
            + ‖x‖ ^ 2) ^ (2 * k + 1)) : ℝ) : ℂ) *
      Complex.I ^ (k - 1) * ((gegenbauerPolynomial (-(k : ℝ)) (k - 1)).map
        (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := sorry

/-- **[BDeBDeS14b, §3.2], p. 6**: for `ℓ = 1, 2, …`, `a_{−2ℓ} = (−1)^{ℓ−1}(1/2π)((2ℓ − 1)!!)²
Fp 1/r^{2ℓ+1}` and `b_{−2ℓ−1} = (−1)^{ℓ−1}(1/2π)(2ℓ − 1)!!(2ℓ + 1)!! Fp ω/r^{2ℓ+2}`, on real test
functions (`a_{−2} = (1/2π)Fp 1/r³` at `ℓ = 1`). -/
theorem section_3_2_boundary_values {f : EuclideanPoint 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin 2) :
    chainDistA (m := 2) (-(2 * (ℓ : ℤ))) 0 (testSchwartz hf hcs) =
        (((-1) ^ (ℓ - 1) * (1 / (2 * Real.pi)) * ((2 * ℓ - 1).doubleFactorial : ℝ) ^ 2 : ℝ) : ℂ) *
          (radialFinitePart 2 (-(2 * ℓ + 1)) f : ℂ) ∧
      chainDistB (m := 2) (-(2 * (ℓ : ℤ) + 1)) 0 j (testSchwartz hf hcs) =
        (((-1) ^ (ℓ - 1) * (1 / (2 * Real.pi)) * ((2 * ℓ - 1).doubleFactorial : ℝ) * ((2 * ℓ
            + 1).doubleFactorial : ℝ) : ℝ) :
          ℂ) * (radialFinitePartCoord 2 j (-(2 * ℓ + 2)) f : ℂ) := sorry

/-- **[BDeBDeS14b, §3.2], pp. 4, 6**: `a_{−2ℓ} = (−∂)^{2ℓ−1}H`, `b_{−2ℓ} = (−∂)^{2ℓ−1}δ`,
`a_{−2ℓ−1} = ∂^{2ℓ}δ`, `b_{−2ℓ−1} = ∂^{2ℓ}H`, `ℓ ≥ 1` (so `a_{−2} = −∂H`, `b_{−2} = −∂δ`). -/
theorem section_3_2_boundary_values_iterated (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (chainDist 2 (-(2 * (ℓ : ℤ))) 0 ChainCoeff.a =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (2 + 1))) => -chainDiracDist D ℓ)^[2
            * ℓ - 1]
          (chainDist 2 (-1) 0 ChainCoeff.b) ∧
      chainDist 2 (-(2 * (ℓ : ℤ))) 0 ChainCoeff.b =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (2 + 1))) => -chainDiracDist D ℓ)^[2
            * ℓ - 1]
          (chainDist 2 (-1) 0 ChainCoeff.a)) ∧
    (chainDist 2 (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.a =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (2 + 1))) => -chainDiracDist D ℓ)^[2
            * ℓ]
          (chainDist 2 (-1) 0 ChainCoeff.a) ∧
      chainDist 2 (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.b =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (2 + 1))) => -chainDiracDist D ℓ)^[2
            * ℓ]
          (chainDist 2 (-1) 0 ChainCoeff.b)) := sorry

/-- **[BDeBDeS14b, Property 2], p. 6** (i): for `k = 1, 2, …`, `−∂a_{−k} = b_{−k−1}`,
`−∂b_{−k−1} = a_{−k−2}`. -/
theorem property_2_i (k : ℕ) (hk : 1 ≤ k) :
    (fun ℓ => -chainDiracDist (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.a) ℓ) =
        chainDist 2 (-(k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist 2 (-(k : ℤ) - 1) 0 ChainCoeff.b) ℓ) =
        chainDist 2 (-(k : ℤ) - 2) 0 ChainCoeff.a := sorry

/-- **[BDeBDeS14b, Property 2], p. 6** (ii): `H[a_{−k}] = b_{−k}`, `H[b_{−k}] = a_{−k}`, `k ≥ 1`. -/
theorem property_2_ii (k : ℕ) (hk : 1 ≤ k) :
    IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.a) (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.b) (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS14b, Property 2], p. 6** (iii): `a_{−j} ∗ a_{−k} = b_{−j} ∗ b_{−k} = a_{−j−k+1}`,
`a_{−j} ∗ b_{−k} = b_{−j} ∗ a_{−k} = b_{−j−k+1}`, `j, k ≥ 1`. -/
theorem property_2_iii (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.a) (chainDist 2 (-(j : ℤ) - k + 1) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.b) (chainDist 2 (-(j : ℤ) - k + 1) 0 ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.b) (chainDist 2 (-(j : ℤ) - k + 1) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist 2 (-(k : ℤ)) 0 ChainCoeff.a) (chainDist 2 (-(j : ℤ) - k + 1) 0 ChainCoeff.b)) := sorry

/-! ### §3.3: the upstream potentials in `ℝ³₊` -/

/-- **[BDeBDeS14b, §3.3], p. 6**: Green's function `½A₀ = −(1/4π)/(x₀² + r²)^{1/2}`, the
fundamental solution of `Δ₃`: `Δ(−1/(4π|y|)) = δ` in `ℝ³`. -/
theorem section_3_3_green {t : ℝ} (ht : 0 < t) (x : 𝔼₂) (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    (2⁻¹ : ℂ) * chainKernelA 0 (x, t) =
        ((-(1 / (4 * Real.pi)) * (1 / √(t ^ 2 + ‖x‖ ^ 2)) : ℝ) : ℂ) ∧
      ∫ y, (-(1 / (4 * Real.pi)) * (1 / ‖y‖) : ℂ) * (Δ φ) y = φ 0 := sorry

/-- **[BDeBDeS14b, (3.1)], p. 6**: `B₀ = (2/σ₃)(x̲/|x̲|²)F₂(r/x₀)`,
`F₂(v) = ∫₀^v η(1 + η²)^{−3/2} dη
= v²/(√(1 + v²) + 1 + v²)`, so `B₀ = (1/2π)x̲/(√(x₀² + r²)(x₀ + √(x₀² + r²)))`, in each coordinate,
`x̲ ≠ 0`. -/
theorem formula_3_1 {t : ℝ} (ht : 0 < t) (i : Fin 2) {x : 𝔼₂} (hx : x ≠ 0) :
    (chainKernelB 0 i (x, t) = (potentialB3 0 i (x, t) : ℂ) ∧
      potentialB3 0 i (x, t) = 1 / (2 * Real.pi) * (x i / ‖x‖ ^ 2) * upPotF 2 (‖x‖ / t)) ∧
    (∀ v : ℝ, upPotF 2 v = v ^ 2 / (√(1 + v ^ 2) + 1 + v ^ 2)) ∧
    potentialB3 0 i (x, t) =
      x i / (2 * Real.pi * √(t ^ 2 + ‖x‖ ^ 2) * (t + √(t ^ 2 + ‖x‖ ^ 2))) := sorry

/-- **[BDeBDeS14b, §3.3], pp. 6–7**: `∂_{x₀}B₀ = Q = B_{−1}` and `−∂B₀ = P = A_{−1}`; the limits
`b₀ = (1/2π)x̲/r²` and `a₀ = −(1/2π)/r` of `B₀` and `A₀` as `x₀ → 0+`. -/
theorem section_3_3_B_zero {q : 𝔼₂ × ℝ} (hq : 0 < q.2) (j : Fin 2)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (2 + 1))) (φ : 𝓢(𝔼₂, ℂ)) :
    (fderiv ℝ (chainKernel 2 0 ChainCoeff.b) q (0, 1) = chainKernel 2 (-1) ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel 2 0 ChainCoeff.b) q = chainKernel 2 (-1) ChainCoeff.a q) ∧
    (Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel 2 0 ChainCoeff.b (x, t)) * φ x) (𝓝[>] 0)
        (𝓝 (chainDist 2 0 0 ChainCoeff.b ℓ φ)) ∧
      IsFunctionDist (chainDistB (m := 2) 0 0 j) fun x => ((1 / (2 * Real.pi) * (x j / ‖x‖ ^ 2) :
        ℝ) : ℂ)) ∧
    (Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel 2 0 ChainCoeff.a (x, t)) * φ x) (𝓝[>] 0)
        (𝓝 (chainDist 2 0 0 ChainCoeff.a ℓ φ)) ∧
      IsFunctionDist (chainDistA (m := 2) 0 0) fun x => ((-(1 / (2 * Real.pi)) / ‖x‖ : ℝ) : ℂ)) := sorry

/-- **[BDeBDeS14b, §3.3], p. 7**: `D̄A₀ = D̄(ē₀B₀) = C_{−1}`; `C₀ = ½A₀ + ½ē₀B₀` has
`D̄C₀ = C_{−1}` and is monogenic; `A₀`, `B₀` satisfy the generalized Cauchy–Riemann system. -/
theorem section_3_3_C_zero {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    (cauchyRiemannConjHS (chainKernel 2 0 ChainCoeff.a) q = chainKernel 2 (-1) ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel 2 0 ChainCoeff.e0b) q = chainKernel 2 (-1) ChainCoeff.c q) ∧
    chainKernel 2 0 ChainCoeff.c q = (2⁻¹ : ℂ) • chainKernel 2 0 ChainCoeff.a q +
      (2⁻¹ : ℂ) • chainKernel 2 0 ChainCoeff.e0b q ∧
    cauchyRiemannConjHS (chainKernel 2 0 ChainCoeff.c) q = chainKernel 2 (-1) ChainCoeff.c q ∧
    IsMonogenicHS (chainKernel 2 0 ChainCoeff.c) {q | 0 < q.2} ∧
    (fderiv ℝ (chainKernel 2 0 ChainCoeff.a) q (0, 1) +
        spatialDiracHS (chainKernel 2 0 ChainCoeff.b) q = 0 ∧
      fderiv ℝ (chainKernel 2 0 ChainCoeff.b) q (0, 1) +
        spatialDiracHS (chainKernel 2 0 ChainCoeff.a) q = 0) := sorry

/-- **[BDeBDeS14b, Property 3], p. 7**: (i) `−∂a₀ = b_{−1} = H`, `−∂b₀ = a_{−1} = δ`;
(ii) `H[a₀] = b₀`, `H[b₀] = a₀`. -/
theorem property_3 :
    ((fun ℓ => -chainDiracDist (chainDist 2 0 0 ChainCoeff.a) ℓ) =
        chainDist 2 (-1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist 2 0 0 ChainCoeff.b) ℓ) =
        chainDist 2 (-1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 0 0 ChainCoeff.a) (chainDist 2 0 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 0 0 ChainCoeff.b) (chainDist 2 0 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS14b, Remark 3.1], p. 7**: in `ℂ₊`, `ln z` is a holomorphic primitive of the Cauchy
kernel `1/z` whose real part `ln|z|` is, up to `1/(2π)`, the fundamental solution of the Laplace
operator; likewise `C₀ = ½A₀ + ½ē₀B₀` is a monogenic primitive of `C_{−1}` in `ℝ³₊` whose scalar
part `½A₀ = −(1/4π)/|x|` is the fundamental solution of `Δ₃`. -/
theorem remark_3_1 {z : ℂ} (hz : 0 < z.im) (ψ : 𝓢(ℂ, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    (HasDerivAt Complex.log z⁻¹ z ∧
      ∫ w, Complex.log ‖w‖ * (Laplacian.laplacian ψ) w = 2 * Real.pi * ψ 0) ∧
    (cauchyRiemannConjHS (chainKernel 2 0 ChainCoeff.c) q = chainKernel 2 (-1) ChainCoeff.c q ∧
      IsMonogenicHS (chainKernel 2 0 ChainCoeff.c) {q | 0 < q.2} ∧
      ∫ y, (-(1 / (4 * Real.pi)) * (1 / ‖y‖) : ℂ) * (Δ φ) y = φ 0) := sorry

/-- **[BDeBDeS14b, §3.3], p. 7**: `A₁ = −(1/2π)ln(x₀ + √(x₀² + r²))`, `∂_{x₀}A₁ = A₀`,
`−∂A₁ = B₀`, and `A₁ → a₁ = −(1/2π)ln r` as `x₀ → 0+`; `a₁ = E₂`, the fundamental solution of
`−Δ₂`. -/
theorem section_3_3_A_one (x : 𝔼₂) (t : ℝ) {q : 𝔼₂ × ℝ} (hq : 0 < q.2) (i : Fin 2)
    (ψ : 𝓢(𝔼₂, ℂ)) :
    potentialA3 1 (x, t) = -(1 / (2 * Real.pi)) * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) ∧
      fderiv ℝ (potentialA3 1) q (0, 1) = potentialA3 0 q ∧
      -fderiv ℝ (potentialA3 1) q (EuclideanSpace.single i 1, 0) = potentialB3 0 i q ∧
      Tendsto (fun t => ∫ x, (potentialA3 1 (x, t) : ℂ) * ψ x) (𝓝[>] 0)
        (𝓝 (∫ x, (boundaryA3 1 ‖x‖ : ℂ) * ψ x)) ∧
      (∀ r : ℝ, boundaryA3 1 r = -(1 / (2 * Real.pi)) * Real.log r) ∧
      ∫ x, (boundaryA3 1 ‖x‖ : ℂ) * (-Δ ψ) x = ψ 0 := sorry

/-- **[BDeBDeS14b, §3.3], p. 7**: `B₁ = (1/2π)(x₀x̲/r²)F₂(r/x₀) − (1/2π)x̲/(x₀² + r²)^{1/2} =
(1/2π)(x̲/r²)(x₀ − √(x₀² + r²))`, `∂_{x₀}B₁ = B₀`, `−∂B₁ = A₀` (`div B₁ = A₀`, `curl B₁ = 0`), and
`B₁ → b₁ = −(1/2π)x̲/r` as `x₀ → 0+`, in each coordinate, `x̲ ≠ 0`. -/
theorem section_3_3_B_one {t : ℝ} (ht : 0 < t) {x : 𝔼₂} (hx : x ≠ 0) {q : 𝔼₂ × ℝ}
    (hq : 0 < q.2) (i k : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    (potentialB3 1 i (x, t) = 1 / (2 * Real.pi) * (t * x i / ‖x‖ ^ 2) * upPotF 2 (‖x‖ / t) -
        1 / (2 * Real.pi) * x i / √(t ^ 2 + ‖x‖ ^ 2) ∧
      potentialB3 1 i (x, t) = 1 / (2 * Real.pi) * (x i / ‖x‖ ^ 2) * (t - √(t ^ 2 + ‖x‖ ^ 2))) ∧
    fderiv ℝ (potentialB3 1 k) q (0, 1) = potentialB3 0 k q ∧
    ∑ i, fderiv ℝ (potentialB3 1 i) q (EuclideanSpace.single i 1, 0) = potentialA3 0 q ∧
    fderiv ℝ (potentialB3 1 k) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (potentialB3 1 i) q (EuclideanSpace.single k 1, 0) ∧
    Tendsto (fun t => ∫ x, (potentialB3 1 i (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, (boundaryB3 1 i x : ℂ) * ψ x)) := sorry

/-- **[BDeBDeS14b, Property 4], p. 8**: (i) `−∂a₁ = b₀`, `−∂b₁ = a₀`: `⟨−∂ᵢa₁, φ⟩ = ∫ a₁∂ᵢφ =
∫ b₀⁽ⁱ⁾φ`, and the scalar and bivector parts of `−∂b₁`; (ii) `H[a₁] = b₁`, `H[b₁] = a₁`, read
through `−∂`: `H[−∂a₁] = H[b₀] = a₀ = −∂b₁` and `H[−∂b₁] = H[a₀] = b₀ = −∂a₁`. -/
theorem property_4 (i k : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    (∫ x, (boundaryA3 1 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        ∫ x, (boundaryB3 0 i x : ℂ) * ψ x ∧
      ∑ i : Fin 2, ∫ x, (boundaryB3 1 i x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        -∫ x, (boundaryA3 0 ‖x‖ : ℂ) * ψ x ∧
      ∫ x, (boundaryB3 1 k x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        ∫ x, (boundaryB3 1 i x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x) ∧
    (IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 0 0 ChainCoeff.b) (chainDist 2 0 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 0 0 ChainCoeff.a) (chainDist 2 0 0 ChainCoeff.b)) := sorry

/-- **[BDeBDeS14b, §3.3], p. 8**: `A₂ = (1/2π)(√(x₀² + r²) − x₀ln(x₀ + √(x₀² + r²)))`,
`∂_{x₀}A₂ = A₁`, `−∂A₂ = B₁`, and `A₂ → a₂ = (1/2π)r` as `x₀ → 0+`. -/
theorem section_3_3_A_two (x : 𝔼₂) (t : ℝ) {q : 𝔼₂ × ℝ} (hq : 0 < q.2) (i : Fin 2)
    (ψ : 𝓢(𝔼₂, ℂ)) :
    potentialA3 2 (x, t) = 1 / (2 * Real.pi) * (√(t ^ 2 + ‖x‖ ^ 2) -
        t * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2))) ∧
      fderiv ℝ (potentialA3 2) q (0, 1) = potentialA3 1 q ∧
      -fderiv ℝ (potentialA3 2) q (EuclideanSpace.single i 1, 0) = potentialB3 1 i q ∧
      Tendsto (fun t => ∫ x, (potentialA3 2 (x, t) : ℂ) * ψ x) (𝓝[>] 0)
        (𝓝 (∫ x, (boundaryA3 2 ‖x‖ : ℂ) * ψ x)) ∧
      ∀ r : ℝ, boundaryA3 2 r = 1 / (2 * Real.pi) * r := sorry

/-- **[BDeBDeS14b, §3.3], p. 8**: `B₂ = (x̲/4π)(1/2 − x₀/(x₀ + √(x₀² + r²)) − ln(x₀ +
√(x₀² + r²)))`, `∂_{x₀}B₂ = B₁`, `−∂B₂ = A₁` (`div B₂ = A₁`, `curl B₂ = 0`), and
`B₂ → b₂ = (x̲/4π)(−ln r + 1/2)` as `x₀ → 0+`, in each coordinate. -/
theorem section_3_3_B_two (x : 𝔼₂) (t : ℝ) {q : 𝔼₂ × ℝ} (hq : 0 < q.2) (i k : Fin 2)
    (ψ : 𝓢(𝔼₂, ℂ)) :
    potentialB3 2 i (x, t) = x i / (4 * Real.pi) * (1 / 2 - t / (t + √(t ^ 2 + ‖x‖ ^ 2)) -
        Real.log (t + √(t ^ 2 + ‖x‖ ^ 2))) ∧
    fderiv ℝ (potentialB3 2 k) q (0, 1) = potentialB3 1 k q ∧
    ∑ i, fderiv ℝ (potentialB3 2 i) q (EuclideanSpace.single i 1, 0) = potentialA3 1 q ∧
    fderiv ℝ (potentialB3 2 k) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (potentialB3 2 i) q (EuclideanSpace.single k 1, 0) ∧
    Tendsto (fun t => ∫ x, (potentialB3 2 i (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, (boundaryB3 2 i x : ℂ) * ψ x)) ∧
    boundaryB3 2 i x = x i / (4 * Real.pi) * (1 / 2 - Real.log ‖x‖) := sorry

/-- **[BDeBDeS14b, Property 5], p. 8**: (i) `−∂a₂ = b₁`, `−∂b₂ = a₁`; (ii) `H[a₂] = b₂`,
`H[b₂] = a₂`, read through `(−∂)²`: `(−∂)²a₂ = −∂b₁ = a₀`, `(−∂)²b₂ = −∂a₁ = b₀`, and
`H[a₀] = b₀`, `H[b₀] = a₀`. -/
theorem property_5 (i k : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    (∫ x, (boundaryA3 2 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        ∫ x, (boundaryB3 1 i x : ℂ) * ψ x ∧
      ∑ i : Fin 2, ∫ x, (boundaryB3 2 i x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        -∫ x, (boundaryA3 1 ‖x‖ : ℂ) * ψ x ∧
      ∫ x, (boundaryB3 2 k x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        ∫ x, (boundaryB3 2 i x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x) ∧
    (IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 0 0 ChainCoeff.a) (chainDist 2 0 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (2 + 1)) (chainDist 2 (-1) 0 ChainCoeff.b)
        (chainDist 2 0 0 ChainCoeff.b) (chainDist 2 0 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS14b, Proposition 3.1], pp. 8–9**: for `j ≥ 1`, `2πA_j = P_j ln(x₀ + √(x₀² + r²)) +
Q_j√(x₀² + r²) + S_j` with real constants `p`, `q`, `s`: for `j = 2k`,
`P_{2k} = ∑_{l<k} p r^{2l}x₀^{2k−1−2l}`, `Q_{2k} = ∑_{l<k} q r^{2l}x₀^{2k−2−2l}`,
`S_{2k} = ∑_{1≤l<k} s r^{2l}x₀^{2k−1−2l}`; for `j = 2k + 1`,
`P_{2k+1} = ∑_{l≤k} p r^{2l}x₀^{2k−2l}`,
`Q_{2k+1} = ∑_{l<k} q r^{2l}x₀^{2k−1−2l}`, `S_{2k+1} = ∑_{1≤l≤k} s r^{2l}x₀^{2k−2l}`: with
`j = 2k` or `2k + 1`, `l` ranges over `range ((j + 1)/2)`, `range (j/2)`, `[1, (j + 1)/2)`. -/
theorem proposition_3_1 {j : ℕ} (hj : 1 ≤ j) (x : 𝔼₂) (t : ℝ) :
    2 * Real.pi * potentialA3 j (x, t) =
      (∑ l ∈ range ((j + 1) / 2), coeffP3 j l * ‖x‖ ^ (2 * l) * t ^ (j - 1 - 2 * l)) *
          Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (∑ l ∈ range (j / 2), coeffQ3 j l * ‖x‖ ^ (2 * l) * t ^ (j - 2 - 2 * l)) *
          √(t ^ 2 + ‖x‖ ^ 2) +
        ∑ l ∈ Ico 1 ((j + 1) / 2), coeffS3 j l * ‖x‖ ^ (2 * l) * t ^ (j - 1 - 2 * l) := sorry

/-- **[BDeBDeS14b, Proposition 3.1], proof, p. 9**: the two conditions `∂_{x₀}A_{j+1} = A_j` and
`A_{j+1} → a_{j+1}` as `x₀ → 0+` hold and determine `A_{j+1}` (`r = |x̲| > 0`). -/
theorem proposition_3_1_conditions (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∀ t, HasDerivAt (fun t => potA3 (n + 1) t r) (potA3 n t r) t) ∧
      Tendsto (fun t => potA3 (n + 1) t r) (𝓝[>] 0) (𝓝 (boundaryA3 (n + 1) r)) ∧
      ∀ {F : ℝ → ℝ}, (∀ t, 0 < t → HasDerivAt F (potA3 n t r) t) →
        Tendsto F (𝓝[>] 0) (𝓝 (boundaryA3 (n + 1) r)) → ∀ {t : ℝ}, 0 < t →
          F t = potA3 (n + 1) t r := sorry

/-- **[BDeBDeS14b, (3.2), (3.3), (3.6), (3.7)], p. 9**: `∂_{x₀}P_{j+1} = P_j`,
`∂_{x₀}S_{j+1} = S_j`, `j ≥ 1`. -/
theorem formula_3_2_3_3 {j : ℕ} (hj : 1 ≤ j) (r t : ℝ) :
    HasDerivAt (fun t => profileP3 (j + 1) t r) (profileP3 j t r) t ∧
      HasDerivAt (fun t => profileS3 (j + 1) t r) (profileS3 j t r) t := sorry

/-- **[BDeBDeS14b, (3.4), (3.8)], p. 9**, corrected: `P_{j+1} + x₀Q_{j+1} +
(x₀² + r²)∂_{x₀}Q_{j+1} = (x₀² + r²)Q_j`; the printed right side `(x₀² + r²)∂_{x₀}Q_j` fails
(`formula_3_4_printed`). -/
theorem formula_3_4 {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    profileP3 (j + 1) t r + t * profileQ3 (j + 1) t r +
        (t ^ 2 + r ^ 2) * deriv (fun t => profileQ3 (j + 1) t r) t =
      (t ^ 2 + r ^ 2) * profileQ3 j t r := sorry

/-- **[BDeBDeS14b, (3.5)], p. 9**: `q⁰_{2k}r^{2k−1} = 2πa_{2k}` (the printed `s⁰_{2k}` read as
`0`): `2πA_{2k}` at `x₀ = 0` is `Q_{2k}(0, r²)r`. -/
theorem formula_3_5 {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    profileQ3 (2 * k) 0 r * r = 2 * Real.pi * boundaryA3 (2 * k) r := sorry

/-- **[BDeBDeS14b, (3.9)], p. 9**: `p⁰_{2k+1}r^{2k} ln r + s⁰_{2k+1}r^{2k} = 2πa_{2k+1}`. -/
theorem formula_3_9 (k : ℕ) (r : ℝ) :
    coeffP3 (2 * k + 1) k * r ^ (2 * k) * Real.log r + coeffS3 (2 * k + 1) k * r ^ (2 * k) =
      2 * Real.pi * boundaryA3 (2 * k + 1) r := sorry

/-- **[BDeBDeS14b, Remark 3.2], p. 10**: `a_{2k} = (−1)^{k+1}(1/2π)r^{2k−1}/((2k − 1)!!)²`,
`a_{2k+1} = (α_{2k}ln r + β_{2k})π^{k+1}/k! r^{2k}`, `α₀ = −1/(2π²)`, `β₀ = 0`,
`α_{2k+2} = −(1/2π)α_{2k}/(2k + 2)`, `β_{2k+2} = −(1/2π)(β_{2k} − α_{2k}/(k + 1))/(2k + 2)`, and
the closed forms `α_{2k} = (−1)^{k+1}/(2^{2k+1}π^{k+2}k!)`,
`β_{2k} = (−1)^kH_k/(2^{2k+1}π^{k+2}k!)`,
`H_k = ∑_{n ≤ k} 1/n`. -/
theorem remark_3_2 (k : ℕ) (r : ℝ) :
    (1 ≤ k → boundaryA3 (2 * k) r =
      (-1) ^ (k + 1) / (2 * Real.pi) * r ^ (2 * k - 1) /
        (((2 * k - 1).doubleFactorial : ℕ) : ℝ) ^ 2) ∧
    boundaryA3 (2 * k + 1) r = (boundaryAlpha3 k * Real.log r + boundaryBeta3 k) *
      Real.pi ^ (k + 1) / k.factorial * r ^ (2 * k) ∧
    (boundaryAlpha3 0 = -1 / (2 * Real.pi ^ 2) ∧ boundaryBeta3 0 = 0 ∧
      boundaryAlpha3 (k + 1) = -(1 / (2 * Real.pi)) * (1 / (2 * k + 2)) * boundaryAlpha3 k ∧
      boundaryBeta3 (k + 1) = -(1 / (2 * Real.pi)) * (1 / (2 * k + 2)) *
        (boundaryBeta3 k - 1 / (k + 1) * boundaryAlpha3 k)) ∧
    boundaryAlpha3 k = (-1) ^ (k + 1) / (2 ^ (2 * k + 1) * Real.pi ^ (k + 2) * k.factorial) ∧
    boundaryBeta3 k = (-1) ^ k * (harmonic k : ℝ) /
      (2 ^ (2 * k + 1) * Real.pi ^ (k + 2) * k.factorial) := sorry

/-- **[BDeBDeS14b, §3.3], p. 10**: `2πA₃`, …, `2πA₆` as printed. -/
theorem section_3_3_explicit (x : 𝔼₂) (t : ℝ) :
    2 * Real.pi * potentialA3 3 (x, t) =
      (-(1 / 2) * t ^ 2 + 1 / 4 * ‖x‖ ^ 2) * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        3 / 4 * t * √(t ^ 2 + ‖x‖ ^ 2) - 1 / 4 * ‖x‖ ^ 2 ∧
    2 * Real.pi * potentialA3 4 (x, t) =
      (-(1 / 6) * t ^ 3 + 1 / 4 * ‖x‖ ^ 2 * t) * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (11 / 36 * t ^ 2 - 1 / 9 * ‖x‖ ^ 2) * √(t ^ 2 + ‖x‖ ^ 2) - 1 / 4 * ‖x‖ ^ 2 * t ∧
    2 * Real.pi * potentialA3 5 (x, t) =
      (-(1 / 24) * t ^ 4 + 1 / 8 * ‖x‖ ^ 2 * t ^ 2 - 1 / 64 * ‖x‖ ^ 4) *
          Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (25 / 288 * t ^ 3 - 55 / 576 * ‖x‖ ^ 2 * t) * √(t ^ 2 + ‖x‖ ^ 2) -
          1 / 8 * ‖x‖ ^ 2 * t ^ 2 + 3 / 128 * ‖x‖ ^ 4 ∧
    2 * Real.pi * potentialA3 6 (x, t) =
      (-(1 / 120) * t ^ 5 + 1 / 24 * ‖x‖ ^ 2 * t ^ 3 - 1 / 64 * ‖x‖ ^ 4 * t) *
          Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (137 / 7200 * t ^ 4 - 607 / 14400 * ‖x‖ ^ 2 * t ^ 2 + 1 / 225 * ‖x‖ ^ 4) *
          √(t ^ 2 + ‖x‖ ^ 2) - 1 / 24 * ‖x‖ ^ 2 * t ^ 3 + 3 / 128 * ‖x‖ ^ 4 * t := sorry

/-- **[BDeBDeS14b, §3.3], pp. 9–10**: the upstream potentials have the boundary values `a_j` of
Remark 3.2: `A_j → a_j` as `x₀ → 0+` against Schwartz functions, every `j ≥ 1`. -/
theorem section_3_3_boundary_values {j : ℕ} (hj : 1 ≤ j) (ψ : 𝓢(𝔼₂, ℂ)) :
    Tendsto (fun t => ∫ x, (potentialA3 j (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, (boundaryA3 j ‖x‖ : ℂ) * ψ x)) := sorry

/-- **[BDeBDeS14b, §3.3], p. 8**, corrected: `D̄A₁ = D̄(ē₀B₁) = C₀`, so `A₁`, `B₁` are conjugate
harmonic potentials of `C₀ = ½A₀ + ½ē₀B₀`, and `C₁ = ½A₁ + ½ē₀B₁` is a monogenic potential of `C₀`
in `ℝ³₊`: `D̄C₁ = C₀`, `DC₁ = 0`; the printed `D̄A_{−1} = D̄(ē₀B_{−1}) = C₀` fails
(`section_3_3_C_one_printed`). `C₀` is the chain's `chainKernel 2 0 c` off the axis. -/
theorem section_3_3_C_one {q : 𝔼₂ × ℝ} (hq : 0 < q.2) (hx : q.1 ≠ 0) :
    (cauchyRiemannConjHS (fun q => (potentialA3 1 q : ℂ) • cliffordC (2 + 1) 1) q =
        halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q ∧
      cauchyRiemannConjHS (fun q => ∑ i : Fin 2, (potentialB3 1 i q : ℂ) •
        cliffordC (2 + 1) (conjGenZero 2 * CliffordAlgebra.ι (euclideanQuadraticForm (2 + 1))
          (standardBasisVector i.succ))) q =
        halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q ∧
      cauchyRiemannConjHS (halfSpacePair (fun q => (potentialA3 1 q : ℂ))
          fun i q => (potentialB3 1 i q : ℂ)) q =
        halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q ∧
      cauchyRiemannHS (halfSpacePair (fun q => (potentialA3 1 q : ℂ))
          fun i q => (potentialB3 1 i q : ℂ)) q = 0) ∧
    halfSpacePair (fun q => (potentialA3 0 q : ℂ)) (fun i q => (potentialB3 0 i q : ℂ)) q =
      chainKernel 2 0 ChainCoeff.c q ∧
    IsMonogenicHS (halfSpacePair (fun q => (potentialA3 1 q : ℂ))
      fun i q => (potentialB3 1 i q : ℂ)) {q : 𝔼₂ × ℝ | 0 < q.2} := sorry

/-- **[BDeBDeS14b, §3.3], p. 8**: `C₂ = ½A₂ + ½ē₀B₂` is a monogenic potential of `C₁` in `ℝ³₊`:
`D̄A₂ = D̄(ē₀B₂) = D̄C₂ = C₁`, `DC₂ = 0`. -/
theorem section_3_3_C_two {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    (cauchyRiemannConjHS (fun q => (potentialA3 2 q : ℂ) • cliffordC (2 + 1) 1) q =
        halfSpacePair (fun q => (potentialA3 1 q : ℂ)) (fun i q => (potentialB3 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (fun q => ∑ i : Fin 2, (potentialB3 2 i q : ℂ) •
        cliffordC (2 + 1) (conjGenZero 2 * CliffordAlgebra.ι (euclideanQuadraticForm (2 + 1))
          (standardBasisVector i.succ))) q =
        halfSpacePair (fun q => (potentialA3 1 q : ℂ)) (fun i q => (potentialB3 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (halfSpacePair (fun q => (potentialA3 2 q : ℂ))
          fun i q => (potentialB3 2 i q : ℂ)) q =
        halfSpacePair (fun q => (potentialA3 1 q : ℂ)) (fun i q => (potentialB3 1 i q : ℂ)) q ∧
      cauchyRiemannHS (halfSpacePair (fun q => (potentialA3 2 q : ℂ))
          fun i q => (potentialB3 2 i q : ℂ)) q = 0) ∧
    IsMonogenicHS (halfSpacePair (fun q => (potentialA3 2 q : ℂ))
      fun i q => (potentialB3 2 i q : ℂ)) {q : 𝔼₂ × ℝ | 0 < q.2} := sorry

/-! ### §4.1: the Cauchy kernel in `ℝ⁴₊` -/

/-- **[BDeBDeS14b, §4.1], p. 11**: `C_{−1} = ½A_{−1} + ½ē₀B_{−1}`, `A_{−1} = P =
(1/π²)x₀/(x₀² + ρ²)²`, `B_{−1} = Q = −(1/π²)x̲/(x₀² + ρ²)²`, in each coordinate. -/
theorem section_4_1_cauchy_kernel {t : ℝ} (ht : 0 < t) (j : Fin 3) (x : 𝔼₃) :
    chainKernel 3 (-1) ChainCoeff.c (x, t) = (2⁻¹ : ℂ) • chainKernel 3 (-1) ChainCoeff.a (x, t) +
        (2⁻¹ : ℂ) • chainKernel 3 (-1) ChainCoeff.e0b (x, t) ∧
      chainKernelA (-1) (x, t) = ((1 / Real.pi ^ 2 * t / (t ^ 2 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) ∧
      chainKernelB (-1) j (x, t) = ((-(1 / Real.pi ^ 2) * x j / (t ^ 2 + ‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14b, §4.1], p. 11**: `a_{−1} = δ`, `b_{−1} = H = −(1/π²)Pv ω/ρ³` on real test
functions (`Pv ω/ρ³ = U_{−3}`), and, as in general, `H[δ] = H`, `H[H] = δ`. -/
theorem section_4_1_boundary_values {f : EuclideanPoint 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (j : Fin 3) :
    (chainDistA (m := 3) (-1) 0 = TemperedDistribution.delta 0 ∧
      chainDistB (m := 3) (-1) 0 j (testSchwartz hf hcs) =
        (-(1 / Real.pi ^ 2) : ℂ) * (radialFinitePartCoord 3 j (-3) f : ℂ)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 (-1) 0 ChainCoeff.a) (chainDist 3 (-1) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 (-1) 0 ChainCoeff.b) (chainDist 3 (-1) 0 ChainCoeff.a)) := sorry

/-! ### §4.2: the downstream potentials in `ℝ⁴₊` -/

/-- **[BDeBDeS14b, §4.2], pp. 11–12**: for `k = 1, 2, …`, `C_{−k−1} = D̄C_{−k} = ½A_{−k−1} +
½ē₀B_{−k−1}` is monogenic, `A_{−k−1} = ∂_{x₀}A_{−k} = −∂B_{−k}`, `B_{−k−1} = ∂_{x₀}B_{−k} =
−∂A_{−k}`. -/
theorem section_4_2_downstream (k : ℕ) {q : 𝔼₃ × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel 3 (-(k : ℤ) - 1) ChainCoeff.c) q =
        chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.c q ∧
      IsMonogenicHS (chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.c) {q | 0 < q.2} ∧
      chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.c q =
        (2⁻¹ : ℂ) • chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.a q +
          (2⁻¹ : ℂ) • chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.e0b q ∧
      ((fderiv ℝ (chainKernel 3 (-(k : ℤ) - 1) ChainCoeff.a) q (0, 1) =
          chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.a q ∧
        -spatialDiracHS (chainKernel 3 (-(k : ℤ) - 1) ChainCoeff.b) q =
          chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.a q) ∧
      (fderiv ℝ (chainKernel 3 (-(k : ℤ) - 1) ChainCoeff.b) q (0, 1) =
          chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.b q ∧
        -spatialDiracHS (chainKernel 3 (-(k : ℤ) - 1) ChainCoeff.a) q =
          chainKernel 3 (-(k : ℤ) - 2) ChainCoeff.b q)) := sorry

/-- **[BDeBDeS14b, §4.2], pp. 11–13**: `A_{−2} = (1/π²)(−3x₀² + ρ²)/(x₀² + ρ²)³`,
`B_{−2} = (4/π²)x₀x̲/(x₀² + ρ²)³`, and the explicit `A_{−3}`, `B_{−3}`, `A_{−4}`, `B_{−4}`. -/
theorem section_4_2_explicit {t : ℝ} (ht : 0 < t) (j : Fin 3) (x : 𝔼₃) :
    (chainKernelA (-2) (x, t) =
        ((1 / Real.pi ^ 2 * (-3 * t ^ 2 + ‖x‖ ^ 2) / (t ^ 2 + ‖x‖ ^ 2) ^ 3 : ℝ) : ℂ) ∧
      chainKernelB (-2) j (x, t) =
        ((4 / Real.pi ^ 2 * (t * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ 3 : ℝ) : ℂ)) ∧
    (chainKernelA (-3) (x, t) =
        ((1 / Real.pi ^ 2 * (12 * t ^ 3 - 12 * t * ‖x‖ ^ 2) / (t ^ 2 + ‖x‖ ^ 2) ^ 4 : ℝ) : ℂ) ∧
      chainKernelB (-3) j (x, t) =
        ((4 / Real.pi ^ 2 * ((-5 * t ^ 2 + ‖x‖ ^ 2) * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ 4 : ℝ) : ℂ)) ∧
    (chainKernelA (-4) (x, t) = ((1 / Real.pi ^ 2 * (-60 * t ^ 4 + 120 * t ^ 2 * ‖x‖ ^ 2 -
        12 * ‖x‖ ^ 4) / (t ^ 2 + ‖x‖ ^ 2) ^ 5 : ℝ) : ℂ) ∧
      chainKernelB (-4) j (x, t) =
        ((24 / Real.pi ^ 2 * ((5 * t ^ 3 - 3 * t * ‖x‖ ^ 2) * x j) / (t ^ 2 + ‖x‖ ^ 2) ^ 5 : ℝ) :
          ℂ)) := sorry

/-- **[BDeBDeS14b, §4.2], p. 12**: `A_{−k} = (−1)^{k+1}(1/π²)(2^{k−1}(k!)²/((k + 2)⋯(2k + 1)))
(ρ^k/(x₀² + ρ²)^{k+1}) i^k C_k^{−k−1/2}(i x₀/ρ)`, `k ≥ 1`, `x̲ ≠ 0`. -/
theorem section_4_2_gegenbauer_A (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) {x : 𝔼₃}
    (hx : x ≠ 0) :
    chainKernelA (-(k : ℤ)) (x, t) =
      (((-1) ^ (k + 1) * (1 / Real.pi ^ 2) * (2 ^ (k - 1) * k.factorial ^ 2 /
        (2 * k + 1).descFactorial k) * (‖x‖ ^ k / (t ^ 2 + ‖x‖ ^ 2) ^ (k + 1)) : ℝ) : ℂ) *
      Complex.I ^ k * ((gegenbauerPolynomial (-(k : ℝ) - 1 / 2) k).map (algebraMap ℝ ℂ)).eval
        (Complex.I * (t / ‖x‖ : ℝ)) := sorry

/-- **[BDeBDeS14b, §4.2], p. 12**: `B_{−k} = (−1)^k(1/π²)(2^{k−1}(k − 1)!k!/((k + 3)⋯(2k + 1)))
(ρ^{k−1}x̲/(x₀² + ρ²)^{k+1}) i^{k−1} C_{k−1}^{−k−1/2}(i x₀/ρ)`, in each coordinate. -/
theorem section_4_2_gegenbauer_B (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) (j : Fin 3)
    {x : 𝔼₃} (hx : x ≠ 0) :
    chainKernelB (-(k : ℤ)) j (x, t) =
      (((-1) ^ k * (1 / Real.pi ^ 2) * (2 ^ (k - 1) * (k - 1).factorial * k.factorial /
        (2 * k + 1).descFactorial (k - 1)) * (‖x‖ ^ (k - 1) * x j / (t ^ 2 + ‖x‖ ^ 2) ^ (k + 1)) :
          ℝ) : ℂ) *
      Complex.I ^ (k - 1) * ((gegenbauerPolynomial (-(k : ℝ) - 1 / 2) (k - 1)).map
        (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := sorry

/-- **[BDeBDeS14b, §4.2], pp. 12–13**: for `ℓ = 1, 2, …`, `a_{−2ℓ} = (−1)^{ℓ−1}2^{ℓ−1}(2ℓ − 1)!! ℓ!
(1/π²) Fp 1/ρ^{2ℓ+2}` and `b_{−2ℓ−1} = (−1)^{ℓ−1}2^ℓ(2ℓ − 1)!!(ℓ + 1)!(1/π²) Fp ω/ρ^{2ℓ+3}`, on real
test functions (`a_{−2} = (1/π²)Fp 1/ρ⁴` at `ℓ = 1`). -/
theorem section_4_2_boundary_values {f : EuclideanPoint 3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hcs : HasCompactSupport f) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin 3) :
    chainDistA (m := 3) (-(2 * (ℓ : ℤ))) 0 (testSchwartz hf hcs) =
        (((-1) ^ (ℓ - 1) * 2 ^ (ℓ - 1) * ((2 * ℓ - 1).doubleFactorial : ℝ) * ℓ.factorial * (1
            / Real.pi ^ 2) :
          ℝ) : ℂ) * (radialFinitePart 3 (-(2 * ℓ + 2)) f : ℂ) ∧
      chainDistB (m := 3) (-(2 * (ℓ : ℤ) + 1)) 0 j (testSchwartz hf hcs) =
        (((-1) ^ (ℓ - 1) * 2 ^ ℓ * ((2 * ℓ - 1).doubleFactorial : ℝ) * (ℓ + 1).factorial * (1
            / Real.pi ^ 2) :
          ℝ) : ℂ) * (radialFinitePartCoord 3 j (-(2 * ℓ + 3)) f : ℂ) := sorry

/-- **[BDeBDeS14b, §4.2], pp. 12–13**: `a_{−2ℓ} = (−∂)^{2ℓ−1}H`, `b_{−2ℓ} = (−∂)^{2ℓ−1}δ`,
`a_{−2ℓ−1} = ∂^{2ℓ}δ`, `b_{−2ℓ−1} = ∂^{2ℓ}H`, `ℓ ≥ 1`. -/
theorem section_4_2_boundary_values_iterated (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (chainDist 3 (-(2 * (ℓ : ℤ))) 0 ChainCoeff.a =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (3 + 1))) =>
          -chainDiracDist D ℓ)^[2 * ℓ - 1] (chainDist 3 (-1) 0 ChainCoeff.b) ∧
      chainDist 3 (-(2 * (ℓ : ℤ))) 0 ChainCoeff.b =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (3 + 1))) =>
          -chainDiracDist D ℓ)^[2 * ℓ - 1] (chainDist 3 (-1) 0 ChainCoeff.a)) ∧
    (chainDist 3 (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.a =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (3 + 1))) =>
          -chainDiracDist D ℓ)^[2 * ℓ] (chainDist 3 (-1) 0 ChainCoeff.a) ∧
      chainDist 3 (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.b =
        (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (3 + 1))) =>
          -chainDiracDist D ℓ)^[2 * ℓ] (chainDist 3 (-1) 0 ChainCoeff.b)) := sorry

/-- **[BDeBDeS14b, §4.2], p. 13**, Property 2 in `ℝ⁴₊` (i): for `k = 1, 2, …`,
`−∂a_{−k} = b_{−k−1}`, `−∂b_{−k−1} = a_{−k−2}`. -/
theorem section_4_2_property_2_i (k : ℕ) (hk : 1 ≤ k) :
    (fun ℓ => -chainDiracDist (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.a) ℓ) =
        chainDist 3 (-(k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist 3 (-(k : ℤ) - 1) 0 ChainCoeff.b) ℓ) =
        chainDist 3 (-(k : ℤ) - 2) 0 ChainCoeff.a := sorry

/-- **[BDeBDeS14b, §4.2], p. 13**, Property 2 in `ℝ⁴₊` (ii): `H[a_{−k}] = b_{−k}`,
`H[b_{−k}] = a_{−k}`, `k ≥ 1`. -/
theorem section_4_2_property_2_ii (k : ℕ) (hk : 1 ≤ k) :
    IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.a) (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.b) (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS14b, §4.2], p. 13**, Property 2 in `ℝ⁴₊` (iii):
`a_{−j} ∗ a_{−k} = b_{−j} ∗ b_{−k} = a_{−j−k+1}`,
`a_{−j} ∗ b_{−k} = b_{−j} ∗ a_{−k} = b_{−j−k+1}`, `j, k ≥ 1`. -/
theorem section_4_2_property_2_iii (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.a) (chainDist 3 (-(j : ℤ) - k + 1) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.b) (chainDist 3 (-(j : ℤ) - k + 1) 0 ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.b) (chainDist 3 (-(j : ℤ) - k + 1) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist 3 (-(k : ℤ)) 0 ChainCoeff.a) (chainDist 3 (-(j : ℤ) - k + 1) 0 ChainCoeff.b)) := sorry

/-! ### §4.3: the upstream potentials in `ℝ⁴₊` -/

/-- **[BDeBDeS14b, §4.3], p. 13**: Green's function `½A₀ = −(1/4π²)/(x₀² + ρ²)`, the fundamental
solution of `Δ₄`: `Δ(−1/(4π²|y|²)) = δ` in `ℝ⁴`. -/
theorem section_4_3_green {t : ℝ} (ht : 0 < t) (x : 𝔼₃) (φ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    (2⁻¹ : ℂ) * chainKernelA 0 (x, t) =
        ((-(1 / (4 * Real.pi ^ 2)) * (1 / (t ^ 2 + ‖x‖ ^ 2)) : ℝ) : ℂ) ∧
      ∫ y, (-(1 / (4 * Real.pi ^ 2)) * (1 / ‖y‖ ^ 2) : ℂ) * (Δ φ) y = φ 0 := sorry

/-- **[BDeBDeS14b, (4.1)], p. 13**: `B₀ = (2/σ₄)(x̲/ρ³)F₃(ρ/x₀)`, `F₃(v) = ∫₀^v η²(1 + η²)^{−2} dη =
½(arctan v − v/(1 + v²))`, so `B₀ = (1/2π²)(x̲/ρ³)(arctan(ρ/x₀) − x₀ρ/(x₀² + ρ²))`, in each
coordinate, `x̲ ≠ 0`. -/
theorem formula_4_1 {t : ℝ} (ht : 0 < t) (i : Fin 3) {x : 𝔼₃} (hx : x ≠ 0) :
    chainKernelB 0 i (x, t) = (potentialB4 0 i (x, t) : ℂ) ∧
    (∀ v : ℝ, upPotF 3 v = (Real.arctan v - v / (1 + v ^ 2)) / 2) ∧
    potentialB4 0 i (x, t) = 1 / (2 * Real.pi ^ 2) * (x i / ‖x‖ ^ 3) *
      (Real.arctan (‖x‖ / t) - t * ‖x‖ / (t ^ 2 + ‖x‖ ^ 2)) := sorry

/-- **[BDeBDeS14b, §4.3], pp. 13–14**: `∂_{x₀}B₀ = Q = B_{−1}`, `−∂B₀ = P = A_{−1}`
(`section_4_3_B_zero_printed` for the printed value of `∂B₀`); the limits
`b₀ = (1/4π)x̲/ρ³` and `a₀ = −(1/2π²)/ρ²`. -/
theorem section_4_3_B_zero {q : 𝔼₃ × ℝ} (hq : 0 < q.2) (j : Fin 3)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (3 + 1))) (φ : 𝓢(𝔼₃, ℂ)) :
    (fderiv ℝ (chainKernel 3 0 ChainCoeff.b) q (0, 1) = chainKernel 3 (-1) ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel 3 0 ChainCoeff.b) q = chainKernel 3 (-1) ChainCoeff.a q) ∧
    (Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel 3 0 ChainCoeff.b (x, t)) * φ x) (𝓝[>] 0)
        (𝓝 (chainDist 3 0 0 ChainCoeff.b ℓ φ)) ∧
      IsFunctionDist (chainDistB (m := 3) 0 0 j) fun x =>
        ((1 / (4 * Real.pi) * (x j / ‖x‖ ^ 3) : ℝ) : ℂ)) ∧
    (Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel 3 0 ChainCoeff.a (x, t)) * φ x) (𝓝[>] 0)
        (𝓝 (chainDist 3 0 0 ChainCoeff.a ℓ φ)) ∧
      IsFunctionDist (chainDistA (m := 3) 0 0) fun x =>
        ((-(1 / (2 * Real.pi ^ 2)) / ‖x‖ ^ 2 : ℝ) : ℂ)) := sorry

/-- **[BDeBDeS14b, §4.3], p. 14**: `D̄A₀ = D̄(ē₀B₀) = C_{−1}`; `C₀ = ½A₀ + ½ē₀B₀` has
`D̄C₀ = C_{−1}` and is monogenic; the generalized Cauchy–Riemann system; and, as in Property 3,
`−∂a₀ = H`, `−∂b₀ = δ`, `H[a₀] = b₀`, `H[b₀] = a₀`. -/
theorem section_4_3_C_zero {q : 𝔼₃ × ℝ} (hq : 0 < q.2) :
    (cauchyRiemannConjHS (chainKernel 3 0 ChainCoeff.a) q = chainKernel 3 (-1) ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel 3 0 ChainCoeff.e0b) q = chainKernel 3 (-1) ChainCoeff.c q) ∧
    cauchyRiemannConjHS (chainKernel 3 0 ChainCoeff.c) q = chainKernel 3 (-1) ChainCoeff.c q ∧
    IsMonogenicHS (chainKernel 3 0 ChainCoeff.c) {q | 0 < q.2} ∧
    (fderiv ℝ (chainKernel 3 0 ChainCoeff.a) q (0, 1) +
        spatialDiracHS (chainKernel 3 0 ChainCoeff.b) q = 0 ∧
      fderiv ℝ (chainKernel 3 0 ChainCoeff.b) q (0, 1) +
        spatialDiracHS (chainKernel 3 0 ChainCoeff.a) q = 0) := sorry

/-- **[BDeBDeS14b, §4.3], p. 14**, Property 3 in `ℝ⁴₊`: `−∂a₀ = b_{−1} = H`, `−∂b₀ = a_{−1} = δ`,
`H[a₀] = b₀`, `H[b₀] = a₀`. -/
theorem section_4_3_property_3 :
    ((fun ℓ => -chainDiracDist (chainDist 3 0 0 ChainCoeff.a) ℓ) =
        chainDist 3 (-1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist 3 0 0 ChainCoeff.b) ℓ) =
        chainDist 3 (-1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 0 0 ChainCoeff.a) (chainDist 3 0 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 0 0 ChainCoeff.b) (chainDist 3 0 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS14b, Remark 4.1], p. 14**: `C₀ = ½A₀ + ½ē₀B₀` is a monogenic primitive of `C_{−1}` in
`ℝ⁴₊` whose scalar part `½A₀ = −(1/4π²)/|x|²` is the fundamental solution of `Δ₄`: a monogenic
logarithm. -/
theorem remark_4_1 {q : 𝔼₃ × ℝ} (hq : 0 < q.2) (φ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    cauchyRiemannConjHS (chainKernel 3 0 ChainCoeff.c) q = chainKernel 3 (-1) ChainCoeff.c q ∧
      IsMonogenicHS (chainKernel 3 0 ChainCoeff.c) {q | 0 < q.2} ∧
      ∫ y, (-(1 / (4 * Real.pi ^ 2)) * (1 / ‖y‖ ^ 2) : ℂ) * (Δ φ) y = φ 0 := sorry

/-- **[BDeBDeS14b, §4.3], p. 14**: `A₁ = (1/2π²)(1/ρ)arctan(ρ/x₀)`, the general expression,
`∂_{x₀}A₁ = A₀`, `−∂A₁ = B₀`; `B₁ = (1/2π²)(x̲/ρ²)((x₀/ρ)arctan(ρ/x₀) − 1)`, `∂_{x₀}B₁ = B₀`,
`−∂B₁ = A₀`; `D̄A₁ = D̄(ē₀B₁) = C₀`, in each coordinate, `x̲ ≠ 0`. -/
theorem section_4_3_A_B_one {t : ℝ} (ht : 0 < t) {x : 𝔼₃} (hx : x ≠ 0) (i : Fin 3)
    {q : 𝔼₃ × ℝ} (hq : 0 < q.2) :
    (chainKernelA 1 (x, t) = (potentialA4 1 (x, t) : ℂ) ∧
      potentialA4 1 (x, t) = 1 / (2 * Real.pi ^ 2) * (1 / ‖x‖) * Real.arctan (‖x‖ / t)) ∧
    (chainKernelB 1 i (x, t) = (potentialB4 1 i (x, t) : ℂ) ∧
      potentialB4 1 i (x, t) = 1 / (2 * Real.pi ^ 2) * (x i / ‖x‖ ^ 2) *
        (t / ‖x‖ * Real.arctan (‖x‖ / t) - 1)) ∧
    ((fderiv ℝ (chainKernel 3 1 ChainCoeff.a) q (0, 1) = chainKernel 3 0 ChainCoeff.a q ∧
        -spatialDiracHS (chainKernel 3 1 ChainCoeff.b) q = chainKernel 3 0 ChainCoeff.a q) ∧
      (fderiv ℝ (chainKernel 3 1 ChainCoeff.b) q (0, 1) = chainKernel 3 0 ChainCoeff.b q ∧
        -spatialDiracHS (chainKernel 3 1 ChainCoeff.a) q = chainKernel 3 0 ChainCoeff.b q)) ∧
    (cauchyRiemannConjHS (chainKernel 3 1 ChainCoeff.a) q = chainKernel 3 0 ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel 3 1 ChainCoeff.e0b) q = chainKernel 3 0 ChainCoeff.c q) := sorry

/-- **[BDeBDeS14b, §4.3], p. 14**: `C₁ = ½A₁ + ½ē₀B₁` is monogenic in `ℝ⁴₊`, and the boundary values
`a₁ = (1/4π)/ρ`, `b₁ = −(1/2π²)x̲/ρ²`, in each coordinate. -/
theorem section_4_3_C_one (i : Fin 3) :
    IsMonogenicHS (chainKernel 3 1 ChainCoeff.c) {q | 0 < q.2} ∧
    IsFunctionDist (chainDistA (m := 3) 1 0) (fun x => ((1 / (4 * Real.pi) / ‖x‖ : ℝ) : ℂ)) ∧
    IsFunctionDist (chainDistB (m := 3) 1 0 i)
      (fun x => ((-(1 / (2 * Real.pi ^ 2)) * (x i / ‖x‖ ^ 2) : ℝ) : ℂ)) := sorry

/-- **[BDeBDeS14b, §4.3], p. 14**, Property 4 in `ℝ⁴₊`, genuine: `−∂a₁ = b₀`, `−∂b₁ = a₀`,
`H[a₁] = b₁`, `H[b₁] = a₁`. -/
theorem section_4_3_property_4 :
    ((fun ℓ => -chainDiracDist (chainDist 3 1 0 ChainCoeff.a) ℓ) =
        chainDist 3 0 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist 3 1 0 ChainCoeff.b) ℓ) =
        chainDist 3 0 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 1 0 ChainCoeff.a) (chainDist 3 1 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 1 0 ChainCoeff.b) (chainDist 3 1 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS14b, §4.3], p. 15**: `A₂ = (1/2π²)((x₀/ρ)arctan(ρ/x₀) + ln√(x₀² + ρ²))`,
`∂_{x₀}A₂ = A₁`, `−∂A₂ = B₁`, `A₂ → a₂ = (1/2π²)ln ρ`, off the axis. -/
theorem section_4_3_A_two {x : 𝔼₃} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) {q : 𝔼₃ × ℝ}
    (hq : q ∈ offAxis4) (i : Fin 3) (ψ : 𝓢(𝔼₃, ℂ)) :
    potentialA4 2 (x, t) = 1 / (2 * Real.pi ^ 2) *
        (t / ‖x‖ * Real.arctan (‖x‖ / t) + Real.log √(t ^ 2 + ‖x‖ ^ 2)) ∧
      fderiv ℝ (potentialA4 2) q (0, 1) = potentialA4 1 q ∧
      fderiv ℝ (potentialA4 2) q (EuclideanSpace.single i 1, 0) = -potentialB4 1 i q ∧
      Tendsto (fun t => ∫ x, (potentialA4 2 (x, t) : ℂ) * ψ x) (𝓝[>] 0)
        (𝓝 (∫ x, (boundaryA4 2 ‖x‖ : ℂ) * ψ x)) ∧
      ∀ r : ℝ, boundaryA4 2 r = 1 / (2 * Real.pi ^ 2) * Real.log r := sorry

/-- **[BDeBDeS14b, §4.3], p. 15**: `B₂ = (1/4π²)((x̲/ρ³)(x₀² + ρ²)arctan(ρ/x₀) − x̲x₀/ρ²)`,
`∂_{x₀}B₂ = B₁`, `−∂B₂ = A₁` (`div B₂ = A₁`, `curl B₂ = 0`), `B₂ → b₂ = (1/8π)x̲/ρ`, in each
coordinate, off the axis. -/
theorem section_4_3_B_two (x : 𝔼₃) (t : ℝ) {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) (i k : Fin 3)
    (ψ : 𝓢(𝔼₃, ℂ)) :
    potentialB4 2 i (x, t) = 1 / (4 * Real.pi ^ 2) * (x i / ‖x‖ ^ 3 * (t ^ 2 + ‖x‖ ^ 2) *
        Real.arctan (‖x‖ / t) - x i * t / ‖x‖ ^ 2) ∧
      fderiv ℝ (potentialB4 2 k) q (0, 1) = potentialB4 1 k q ∧
      ∑ i : Fin 3, fderiv ℝ (potentialB4 2 i) q (EuclideanSpace.single i 1, 0) =
        potentialA4 1 q ∧
      fderiv ℝ (potentialB4 2 k) q (EuclideanSpace.single i 1, 0) =
        fderiv ℝ (potentialB4 2 i) q (EuclideanSpace.single k 1, 0) ∧
      Tendsto (fun t => ∫ x, (potentialB4 2 i (x, t) : ℂ) * ψ x) (𝓝[>] 0)
        (𝓝 (∫ x, ((x i / (8 * Real.pi * ‖x‖) : ℝ) : ℂ) * ψ x)) := sorry

/-- **[BDeBDeS14b, §4.3], p. 15**: `C₂ = ½A₂ + ½ē₀B₂` is a monogenic potential of
`C₁ = chainKernel 3 1 c`: `D̄A₂ = D̄(ē₀B₂) = D̄C₂ = C₁`, `DC₂ = 0`, off the axis. -/
theorem section_4_3_C_two {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    (cauchyRiemannConjHS (fun q => (potentialA4 2 q : ℂ) • cliffordC (3 + 1) 1) q =
        halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (fun q => ∑ i : Fin 3, (potentialB4 2 i q : ℂ) •
        cliffordC (3 + 1) (conjGenZero 3 * CliffordAlgebra.ι (euclideanQuadraticForm (3 + 1))
          (standardBasisVector i.succ))) q =
        halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q ∧
      cauchyRiemannConjHS (halfSpacePair (fun q => (potentialA4 2 q : ℂ))
          fun i q => (potentialB4 2 i q : ℂ)) q =
        halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q ∧
      cauchyRiemannHS (halfSpacePair (fun q => (potentialA4 2 q : ℂ))
          fun i q => (potentialB4 2 i q : ℂ)) q = 0) ∧
    halfSpacePair (fun q => (potentialA4 1 q : ℂ)) (fun i q => (potentialB4 1 i q : ℂ)) q =
      chainKernel 3 1 ChainCoeff.c q ∧
    IsMonogenicHS (halfSpacePair (fun q => (potentialA4 2 q : ℂ))
      fun i q => (potentialB4 2 i q : ℂ)) offAxis4 := sorry

/-- **[BDeBDeS14b, §4.3], p. 15**, Property 5 in `ℝ⁴₊`: (i) `−∂a₂ = b₁`, `−∂b₂ = a₁`; (ii) read
through `(−∂)²`: `(−∂)²a₂ = −∂b₁ = a₀`, `(−∂)²b₂ = −∂a₁ = b₀`, `H[a₀] = b₀`, `H[b₀] = a₀`. -/
theorem section_4_3_property_5 (i k : Fin 3) (ψ : 𝓢(𝔼₃, ℂ)) :
    (∫ x, (boundaryA4 2 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        ∫ x, ((-(x i) / (2 * Real.pi ^ 2 * ‖x‖ ^ 2) : ℝ) : ℂ) * ψ x ∧
      ∑ i : Fin 3, ∫ x, ((x i / (8 * Real.pi * ‖x‖) : ℝ) : ℂ) *
          (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x = -∫ x, (boundaryA4 1 ‖x‖ : ℂ) * ψ x ∧
      ∫ x, ((x k / (8 * Real.pi * ‖x‖) : ℝ) : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
        ∫ x, ((x i / (8 * Real.pi * ‖x‖) : ℝ) : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x) ∧
    (IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 0 0 ChainCoeff.a) (chainDist 3 0 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (3 + 1)) (chainDist 3 (-1) 0 ChainCoeff.b)
        (chainDist 3 0 0 ChainCoeff.b) (chainDist 3 0 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS14b, Proposition 4.1], pp. 15–16**: for `j ≥ 1`, `2πA_j = U_j(1/ρ)arctan(ρ/x₀) +
V_j ln√(x₀² + ρ²) + W_j` with real constants: `U_j = ∑_{l<(j+1)/2} u ρ^{2l}x₀^{j−1−2l}`,
`V_j = ∑_{l<j/2} v ρ^{2l}x₀^{j−2−2l}`, `W_j = ∑_{l<j/2} w ρ^{2l}x₀^{j−2−2l}` (for `j = 2k`,
`2k + 1` the printed index ranges), `x̲ ≠ 0`. -/
theorem proposition_4_1 {j : ℕ} (hj : 1 ≤ j) {x : 𝔼₃} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    2 * Real.pi * potentialA4 j (x, t) =
      (∑ l ∈ range ((j + 1) / 2), coeffU4 j l * ‖x‖ ^ (2 * l) * t ^ (j - 1 - 2 * l)) *
          (Real.arctan (‖x‖ / t) / ‖x‖) +
        (∑ l ∈ range (j / 2), coeffV4 j l * ‖x‖ ^ (2 * l) * t ^ (j - 2 - 2 * l)) *
          Real.log √(t ^ 2 + ‖x‖ ^ 2) +
        ∑ l ∈ range (j / 2), coeffW4 j l * ‖x‖ ^ (2 * l) * t ^ (j - 2 - 2 * l) := sorry

/-- **[BDeBDeS14b, Proposition 4.1], proof, p. 15**: the two conditions `∂_{x₀}A_{j+1} = A_j` and
`A_{j+1} → a_{j+1}` as `x₀ → 0+` hold and determine `A_{j+1}`, `x̲ ≠ 0`. -/
theorem proposition_4_1_conditions (n : ℕ) {x : 𝔼₃} (hx : x ≠ 0) :
    (∀ t, HasDerivAt (fun s => potentialA4 (n + 1) (x, s)) (potentialA4 n (x, t)) t) ∧
      Tendsto (fun s => potentialA4 (n + 1) (x, s)) (𝓝[>] 0) (𝓝 (boundaryA4 (n + 1) ‖x‖)) ∧
      ∀ {F : ℝ → ℝ}, (∀ t, 0 < t → HasDerivAt F (potentialA4 n (x, t)) t) →
        Tendsto F (𝓝[>] 0) (𝓝 (boundaryA4 (n + 1) ‖x‖)) → ∀ {t : ℝ}, 0 < t →
          F t = potentialA4 (n + 1) (x, t) := sorry

/-- **[BDeBDeS14b, (4.2), (4.3), (4.6), (4.7)], p. 16**: `∂_{x₀}U_{j+1} = U_j`,
`∂_{x₀}V_{j+1} = V_j`. -/
theorem formula_4_2_4_3 (n : ℕ) (t r : ℝ) :
    HasDerivAt (fun s => profileU4 (n + 1) s r) (profileU4 n t r) t ∧
      HasDerivAt (fun s => profileV4 (n + 1) s r) (profileV4 n t r) t := sorry

/-- **[BDeBDeS14b, (4.4), (4.8)], p. 16**: `−U_j + x₀V_j + (x₀² + r²)∂_{x₀}W_j = (x₀² + r²)W_{j−1}`,
`j ≥ 2`. -/
theorem formula_4_4 {j : ℕ} (hj : 2 ≤ j) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    -profileU4 j t r + t * profileV4 j t r + (t ^ 2 + r ^ 2) * deriv (fun s => profileW4 j s r) t =
      (t ^ 2 + r ^ 2) * profileW4 (j - 1) t r := sorry

/-- **[BDeBDeS14b, (4.5)], p. 16**: `v⁰_{2k}r^{2k−2}ln r + w⁰_{2k}r^{2k−2} = 2πa_{2k}`. -/
theorem formula_4_5 {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    coeffV4 (2 * k) (k - 1) * r ^ (2 * k - 2) * Real.log r +
        coeffW4 (2 * k) (k - 1) * r ^ (2 * k - 2) = 2 * Real.pi * boundaryA4 (2 * k) r := sorry

/-- **[BDeBDeS14b, (4.9)], p. 16**: `(π/2)u⁰_{2k+1}r^{2k−1} = 2πa_{2k+1}`. -/
theorem formula_4_9 (k : ℕ) (r : ℝ) :
    Real.pi / 2 * coeffU4 (2 * k + 1) k * r ^ (2 * (k : ℤ) - 1) =
      2 * Real.pi * boundaryA4 (2 * k + 1) r := sorry

/-- **[BDeBDeS14b, Remark 4.2], pp. 16–17**: `a_{2k+1} = (−1)^k(1/π)(1/2^{k+2})(1/k!)(1/(2k − 1)!!)
r^{2k−1}`, `a_{2k} = −(α_{2k−2}ln r + β_{2k−2})2^kπ^k/(2k − 1)!! r^{2k−2}`, `α₀ = −1/(4π³)`, `β₀ =
0`,
the recursions, and the closed forms `α_{2k} = (−1)^{k+1}/(2^{2k+2}π^{k+3}k!)`,
`β_{2k} = (−1)^k(H_{2k+1} − 1)/(2^{2k+2}π^{k+3}k!)`. -/
theorem remark_4_2 (k : ℕ) (r : ℝ) :
    boundaryA4 (2 * k + 1) r = (-1) ^ k * (1 / Real.pi) * (1 / 2 ^ (k + 2)) *
      (1 / (k.factorial : ℝ)) * (1 / ((2 * k - 1).doubleFactorial : ℝ)) * r ^ (2 * (k : ℤ) - 1) ∧
    (1 ≤ k → boundaryA4 (2 * k) r = -(boundaryAlpha4 (k - 1) * Real.log r +
      boundaryBeta4 (k - 1)) * 2 ^ k * Real.pi ^ k / ((2 * k - 1).doubleFactorial : ℝ) * r ^ (2
          * k - 2)) ∧
    (boundaryAlpha4 0 = -1 / (4 * Real.pi ^ 3) ∧ boundaryBeta4 0 = 0 ∧
      boundaryAlpha4 (k + 1) = -(1 / (2 * Real.pi)) * (1 / (2 * k + 2)) * boundaryAlpha4 k ∧
      boundaryBeta4 (k + 1) = -(1 / (2 * Real.pi)) * (1 / (2 * k + 2)) *
        (boundaryBeta4 k - (4 * k + 5) / ((2 * k + 2) * (2 * k + 3)) * boundaryAlpha4 k)) ∧
    boundaryAlpha4 k = (-1) ^ (k + 1) / (2 ^ (2 * k + 2) * Real.pi ^ (k + 3) * (k.factorial : ℝ)) ∧
    boundaryBeta4 k = (-1) ^ k * ((harmonic (2 * k + 1) : ℝ) - 1) /
      (2 ^ (2 * k + 2) * Real.pi ^ (k + 3) * (k.factorial : ℝ)) := sorry

/-- **[BDeBDeS14b, §4.3], p. 17**: `2πA₃`, …, `2πA₆` as printed, `QUAT = (1/ρ)arctan(ρ/x₀)`,
`LNSQ = ln√(x₀² + ρ²)`, `x̲ ≠ 0`. -/
theorem section_4_3_explicit {x : 𝔼₃} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    2 * Real.pi * potentialA4 3 (x, t) =
      1 / (2 * Real.pi) * (t ^ 2 - ‖x‖ ^ 2) * (Real.arctan (‖x‖ / t) / ‖x‖) +
        1 / Real.pi * t * Real.log √(t ^ 2 + ‖x‖ ^ 2) - 1 / (2 * Real.pi) * t ∧
    2 * Real.pi * potentialA4 4 (x, t) =
      (1 / (6 * Real.pi) * t ^ 3 - 1 / (2 * Real.pi) * ‖x‖ ^ 2 * t) * (Real.arctan (‖x‖ / t)
          / ‖x‖) +
        (1 / (2 * Real.pi) * t ^ 2 - 1 / (6 * Real.pi) * ‖x‖ ^ 2) * Real.log √(t ^ 2 + ‖x‖ ^ 2) -
          5 / (12 * Real.pi) * t ^ 2 + 5 / (36 * Real.pi) * ‖x‖ ^ 2 ∧
    2 * Real.pi * potentialA4 5 (x, t) =
      (1 / (24 * Real.pi) * t ^ 4 - 1 / (4 * Real.pi) * ‖x‖ ^ 2 * t ^ 2 +
          1 / (24 * Real.pi) * ‖x‖ ^ 4) * (Real.arctan (‖x‖ / t) / ‖x‖) +
        (1 / (6 * Real.pi) * t ^ 3 - 1 / (6 * Real.pi) * ‖x‖ ^ 2 * t) * Real.log √(t ^ 2
            + ‖x‖ ^ 2) -
          13 / (72 * Real.pi) * t ^ 3 + 13 / (72 * Real.pi) * ‖x‖ ^ 2 * t ∧
    2 * Real.pi * potentialA4 6 (x, t) =
      (1 / (120 * Real.pi) * t ^ 5 - 1 / (12 * Real.pi) * ‖x‖ ^ 2 * t ^ 3 +
          1 / (24 * Real.pi) * ‖x‖ ^ 4 * t) * (Real.arctan (‖x‖ / t) / ‖x‖) +
        (1 / (24 * Real.pi) * t ^ 4 - 1 / (12 * Real.pi) * ‖x‖ ^ 2 * t ^ 2 +
          1 / (120 * Real.pi) * ‖x‖ ^ 4) * Real.log √(t ^ 2 + ‖x‖ ^ 2) -
        77 / (1440 * Real.pi) * t ^ 4 + 77 / (720 * Real.pi) * ‖x‖ ^ 2 * t ^ 2 -
          77 / (7200 * Real.pi) * ‖x‖ ^ 4 := sorry

/-- **[BDeBDeS14b, §4.3], pp. 15–17**: the upstream potentials have the boundary values `a_j` of
Remark 4.2: `A_j → a_j` as `x₀ → 0+` against Schwartz functions, every `j ≥ 1`. -/
theorem section_4_3_boundary_values {j : ℕ} (hj : 1 ≤ j) (ψ : 𝓢(𝔼₃, ℂ)) :
    Tendsto (fun t => ∫ x, (potentialA4 j (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, (boundaryA4 j ‖x‖ : ℂ) * ψ x)) := sorry

/-! ### Errata -/

/-- **[BDeBDeS14b, (3.4), (3.8)], p. 9**, as printed: `P_{j+1} + x₀Q_{j+1} +
(x₀² + r²)∂_{x₀}Q_{j+1} = (x₀² + r²)∂_{x₀}Q_j`. It fails at `j = 2` (`formula_3_4`: the right side
is `(x₀² + r²)Q_j`). -/
theorem formula_3_4_printed :
    ¬ ∀ j : ℕ, 1 ≤ j → ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      profileP3 (j + 1) t r + t * profileQ3 (j + 1) t r +
          (t ^ 2 + r ^ 2) * deriv (fun t => profileQ3 (j + 1) t r) t =
        (t ^ 2 + r ^ 2) * deriv (fun t => profileQ3 j t r) t := sorry

/-- **[BDeBDeS14b, §3.3], p. 8, and §4.3, p. 14**, as printed: `D̄A_{−1} = D̄(ē₀B_{−1}) = C₀`. It
fails for every `m ≥ 2` (`D̄A_{−1} = C_{−2}`); the statement meant is `section_3_3_C_one`. -/
theorem section_3_3_C_one_printed {m : ℕ} (hm : 2 ≤ m) :
    (¬ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
      cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.a) q = chainKernel m 0 ChainCoeff.c q) ∧
    ¬ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
      cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.e0b) q =
        chainKernel m 0 ChainCoeff.c q := sorry

/-- **[BDeBDeS14b, §4.3], p. 13**, as printed: `∂B₀ = −(1/π²)x₀/(x₀² + ρ²) = −P`. It fails
(`section_4_3_B_zero`: `−∂B₀ = P = (1/π²)x₀/(x₀² + ρ²)²`). -/
theorem section_4_3_B_zero_printed :
    ¬ ∀ q : 𝔼₃ × ℝ, 0 < q.2 → spatialDiracHS (chainKernel 3 0 ChainCoeff.b) q =
      ((-(1 / Real.pi ^ 2 * q.2 / (q.2 ^ 2 + ‖q.1‖ ^ 2)) : ℝ) : ℂ) • cliffordC (3 + 1) 1 := sorry

end CliffordAnalysis.Comparator.BDeBDeS14b
