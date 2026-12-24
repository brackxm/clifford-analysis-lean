/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.HarmonicPotentialValues
public import ClassicalAnalysis.HalfSpace.UpperHalfPlaneLog

/-!
# The comparator challenge: [BDeBDeS14]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2014HarmonicMonogenicPotentials.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Topology ClassicalAnalysis Set

open scoped ContDiff FourierTransform SchwartzMap LineDeriv

namespace CliffordAnalysis.Comparator.BDeBDeS14

/-! ### §1: the logarithm in the upper half-plane -/

/-- **[BDeBDeS14, §1 (i)], p. 1**: `ln z = ln|z| + i arg z` is holomorphic in `ℂ₊`, with
`arg z = π/2 − arctan(x/y)`. -/
theorem introduction_i :
    DifferentiableOn ℂ Complex.log {z : ℂ | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → Complex.arg z = Real.pi / 2 - Real.arctan (z.re / z.im) := sorry

/-- **[BDeBDeS14, §1 (ii)], p. 1**: `ln|z|` is, up to `1/(2π)`, the fundamental solution of
`Δ₂`: `Δ(ln|z|/(2π)) = δ`, i.e. `∫ ln|z| Δφ = 2πφ(0)`. -/
theorem introduction_ii (φ : 𝓢(ℂ, ℂ)) :
    ∫ z, Complex.log ‖z‖ * (Laplacian.laplacian φ) z = 2 * Real.pi * φ 0 := sorry

/-- **[BDeBDeS14, §1 (iii)], p. 2**: `d/dz ln z = ∂ₓ ln z = (−i∂_y) ln z = 1/z` in `ℂ₊`. -/
theorem introduction_iii {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt Complex.log z⁻¹ z ∧ HasDerivAt (fun t : ℝ => Complex.log (z + t)) z⁻¹ 0 ∧
      HasDerivAt (fun t : ℝ => Complex.log (z + t * Complex.I)) (Complex.I * z⁻¹) 0 := sorry

/-- **[BDeBDeS14, §1 (iv)], p. 2**: the Cauchy–Riemann system `∂ₓ ln r = ∂_y arg z = x/(x² + y²)`,
`∂_y ln r = −∂ₓ arg z = y/(x² + y²)`, `y > 0`, and `D(2 ln r) = D(2i arg z) = 1/z`,
`D = ½(∂ₓ − i∂_y)`. -/
theorem introduction_iv {x y : ℝ} (hy : 0 < y) :
    (HasDerivAt (fun x : ℝ => Real.log √(x ^ 2 + y ^ 2)) (x / (x ^ 2 + y ^ 2)) x ∧
      HasDerivAt (fun y : ℝ => Real.pi / 2 - Real.arctan (x / y)) (x / (x ^ 2 + y ^ 2)) y) ∧
    (HasDerivAt (fun y : ℝ => Real.log √(x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) y ∧
      HasDerivAt (fun x : ℝ => Real.pi / 2 - Real.arctan (x / y)) (-(y / (x ^ 2 + y ^ 2))) x) ∧
    ((1 / 2 : ℂ) * (2 * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) -
        Complex.I * (2 * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ))) = ((x : ℂ) + y * Complex.I)⁻¹ ∧
      (1 / 2 : ℂ) * (2 * Complex.I * ((-(y / (x ^ 2 + y ^ 2)) : ℝ) : ℂ) -
        Complex.I * (2 * Complex.I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))) =
          ((x : ℂ) + y * Complex.I)⁻¹) := sorry

/-- **[BDeBDeS14, §1 (v)], p. 2**: on the line `ℝ = EuclideanSpace ℝ (Fin 1)`,
`lim_{y→0+} 1/z = Pv 1/x − iπδ` against Schwartz functions, `Pv 1/x = U*_{−1}`. -/
theorem introduction_v_cauchy (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    Tendsto (fun y : ℝ => ∫ x : EuclideanSpace ℝ (Fin 1), (((x 0 : ℂ) + y * Complex.I)⁻¹) * φ x)
      (𝓝[>] 0) (𝓝 (pvInvLine φ - Real.pi * Complex.I * φ 0)) := sorry

/-- **[BDeBDeS14, §1 (v)], p. 3**, corrected: `∂ₓ ln|x| = Pv 1/x`, and the Hilbert pairs
`H[πδ] = Pv 1/x`, `H[Pv 1/x] = −πδ`, `H = (1/π)Pv 1/x ∗`, genuine convolutions; the last is
`H[ln|x|] = πY(−x)` read through `∂ₓ` (`∂ₓ(πY(−x)) = −πδ`). The printed `H[Pv 1/x] = πδ` fails
(`introduction_v_printed`). -/
theorem introduction_v_hilbert (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    -∫ x, Complex.log ‖x‖ * (∂_{(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 1))} φ) x = pvInvLine φ ∧
    IsTemperedConvolution ((1 / Real.pi : ℂ) • pvInvLine)
      ((Real.pi : ℂ) • TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))) pvInvLine ∧
    IsTemperedConvolution ((1 / Real.pi : ℂ) • pvInvLine) pvInvLine
      ((-(Real.pi : ℂ)) • TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))) := sorry

/-- **[BDeBDeS14, §1 (iii)], p. 2**: `1/(πz)` is the fundamental solution of `D = ½(∂ₓ + i∂_y)`:
`D(1/(πz)) = δ`, i.e. `−∫ (1/(πz)) Dφ = φ(0)`. -/
theorem introduction_iii_fundamental (φ : 𝓢(ℂ, ℂ)) :
    -∫ z : ℂ, (1 / (Real.pi * z)) *
      ((1 / 2 : ℂ) * ((∂_{(1 : ℂ)} φ) z + Complex.I * (∂_{Complex.I} φ) z)) = φ 0 := sorry

/-- **[BDeBDeS14, §1 (v)], p. 2**: `lim_{y→0+} ln z = ln|x| + iπY(−x)` against Schwartz functions
on the line. -/
theorem introduction_v_log (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, Complex.log (x + y * Complex.I) * φ x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (((Real.log |x| : ℝ) : ℂ) + if x < 0 then (Real.pi : ℂ) * Complex.I else 0) *
        φ x)) := sorry

/-- **[BDeBDeS14, §1 (v)], p. 2**, the commutative scheme: `∂ₓ(πY(−x)) = −πδ`, i.e.
`−∫ πY(−x) φ′ = −πφ(0)`. -/
theorem introduction_v_heaviside (φ : 𝓢(ℝ, ℂ)) :
    -∫ x : ℝ, (if x < 0 then (Real.pi : ℂ) else 0) * deriv φ x = -(Real.pi : ℂ) * φ 0 := sorry

/-! ### §2: Clifford analysis -/

/-- **[BDeBDeS14, §2], p. 4**: `F` is monogenic iff `DF = 0`: `∂F = 2e₀DF`, `D = ½ē₀∂`. -/
theorem section_2_monogenic {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) (q : EuclideanSpace ℝ (Fin m) × ℝ) :
    diracHS F q = (2 : ℂ) • cliffordLift m (Algebra.lmul ℝ _
      (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0)))
        (cauchyRiemannHS F q) := sorry

/-- **[BDeBDeS14, Proposition 2.1 (i)], p. 6**: `T*_α ∗ T*_β = c_m(α, β)T*_{α+β+m}`, genuine for
`(α, β) ∈ Ω` (where `c_m(α, β)` is finite). -/
theorem proposition_2_1_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (α, β) ∈ convOmegaSet (Module.finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + Module.finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β)
      (convConst V α β • tStar V (α + β + Module.finrank ℝ V)) := sorry

/-- **[BDeBDeS14, Proposition 2.1 (ii)], p. 6**: `U*_α ∗ T*_β = T*_β ∗ U*_α = c_m(α − 1, β)
U*_{α+β+m}`, in the direction `v`. -/
theorem proposition_2_1_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (α + 1, β) ∈ convOmegaSet (Module.finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + Module.finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedConvolution (uStar V v α) (tStar V β)
        (convConst V (α - 1) β • uStar V v (α + β + Module.finrank ℝ V)) ∧
      IsTemperedConvolution (tStar V β) (uStar V v α)
        (convConst V (α - 1) β • uStar V v (α + β + Module.finrank ℝ V)) := sorry

/-- **[BDeBDeS14, Proposition 2.1 (iii)], p. 6**: `U*_α ∗ U*_β = π^{m/2+1}Γ(−(α + β + m)/2)/
(Γ((1 − α)/2)Γ((1 − β)/2)) T*_{α+β+m}`, the scalar part `−∑ᵢ U*_{α,i} ∗ U*_{β,i}`. -/
theorem proposition_2_1_iii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (α + 1, β + 1) ∈ convOmegaSet (Module.finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + Module.finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      ((-convConstUU V α β) • tStar V (α + β + Module.finrank ℝ V)) := sorry

/-- **[BDeBDeS14, Remark 2.3], p. 6**: the convolution of two members of the `U`-family is
commutative: `U*_α ∗ U*_β = U*_β ∗ U*_α`. -/
theorem remark_2_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {ι : Type*} [Fintype ι] {S T : ι → 𝓢'(V, ℂ)} {W : 𝓢'(V, ℂ)}
    (h : IsTemperedConvolutionSum S T W) : IsTemperedConvolutionSum T S W := sorry

/-- **[BDeBDeS14, Remark 2.4], p. 6**: the convolutions of the members of the chain are
associative: `(D₁ ∗ D₂) ∗ D₃ = D₁ ∗ (D₂ ∗ D₃)`, both genuine and equal to
`D(j + k + l + 2, s + t + u, XYZ)`. -/
theorem remark_2_4 {m : ℕ} (hm : 0 < m) {j k l : ℤ} (hj : j + 1 < m)
    (hl : l + 1 < m) (hjk : j + k + 2 < m) (hkl : k + l + 2 < m) (hjkl : j + k + l + 3 < m)
    {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (X Y Z : ChainCoeff) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (j + k + 1) (s + t) (X * Y))
        (chainDist m l u Z) (chainDist m (j + k + l + 2) (s + t + u) (X * Y * Z)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j s X)
        (chainDist m (k + l + 1) (t + u) (Y * Z))
        (chainDist m (j + k + l + 2) (s + t + u) (X * Y * Z)) := sorry

/-! ### §3: a conjugate harmonic to Green's function -/

/-- **[BDeBDeS14, (3.1)], p. 7**: Green's function `A₀ = −(2/(m − 1))(1/σ_{m+1})/|x|^{m−1}`,
`|x|² = x₀² + |x̲|²`, `m ≥ 2`. -/
theorem formula_3_1 {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelA 0 (x, t) = ((-(2 / ((m : ℝ) - 1) * (1 / sphereAreaHS m)) *
      (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §3], p. 7**: `C₀ = ½A₀ + ½ē₀B₀` is monogenic in `ℝ₊^{m+1}`, `m ≥ 2`;
`ē₀B₀ = ē₀ · B₀`. -/
theorem section_3_monogenic {m : ℕ} (hm : 2 ≤ m) :
    IsMonogenicHS (chainKernel m 0 ChainCoeff.c) {q | 0 < q.2} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        chainKernel m 0 ChainCoeff.c q = (2⁻¹ : ℂ) • chainKernel m 0 ChainCoeff.a q +
          (2⁻¹ : ℂ) • chainKernel m 0 ChainCoeff.e0b q ∧
        chainKernel m 0 ChainCoeff.e0b q =
          cliffordLift m (conjGenZeroOp m) (chainKernel m 0 ChainCoeff.b q) := sorry

/-- **[BDeBDeS14, (3.2)], p. 7**: the generalized Cauchy–Riemann system
`∂_{x₀}A₀ + ∂B₀ = 0`, `∂_{x₀}B₀ + ∂A₀ = 0` in `ℝ₊^{m+1}`, `m ≥ 2`. -/
theorem formula_3_2 {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m 0 ChainCoeff.a) q (0, 1) +
        spatialDiracHS (chainKernel m 0 ChainCoeff.b) q = 0 ∧
      fderiv ℝ (chainKernel m 0 ChainCoeff.b) q (0, 1) +
        spatialDiracHS (chainKernel m 0 ChainCoeff.a) q = 0 := sorry

/-- **[BDeBDeS14, (3.3)], p. 7**: `∂B₀ = −P = −A_{−1}`, `∂_{x₀}B₀ = Q = B_{−1}`, `m ≥ 2`. -/
theorem formula_3_3 {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    -spatialDiracHS (chainKernel m 0 ChainCoeff.b) q = chainKernel m (-1) ChainCoeff.a q ∧
      fderiv ℝ (chainKernel m 0 ChainCoeff.b) q (0, 1) = chainKernel m (-1) ChainCoeff.b q := sorry

/-- **[BDeBDeS14, (3.4)], p. 7**: `F_m(v) = (v^m/m) ₂F₁((m + 1)/2, m/2; m/2 + 1; −v²)`, on the
disc of convergence of mathlib's `₂F₁`, `0 ≤ v < 1`, `m ≥ 2`. -/
theorem formula_3_4 {m : ℕ} (hm : 2 ≤ m) {v : ℝ} (hv : 0 ≤ v) (hv1 : v < 1) :
    upPotF m v = v ^ m / m *
      ordinaryHypergeometric (((m : ℝ) + 1) / 2) ((m : ℝ) / 2) ((m : ℝ) / 2 + 1) (-v ^ 2) := sorry

/-- **[BDeBDeS14, (3.4)], p. 7**, for every `v ≥ 0`, the printed `₂F₁` read in Pfaff's form (its
continuation beyond the disc): `F_m(v) = (v^m/(m(1 + v²)^{m/2})) ₂F₁(1/2, m/2; m/2 + 1;
v²/(1 + v²))`. -/
theorem formula_3_4_pfaff {m : ℕ} (hm : 2 ≤ m) {v : ℝ} (hv : 0 ≤ v) :
    upPotF m v = v ^ m / (m * √(1 + v ^ 2) ^ m) *
      ordinaryHypergeometric (1 / 2 : ℝ) ((m : ℝ) / 2) ((m : ℝ) / 2 + 1) (v ^ 2 / (1 + v ^ 2)) := sorry

/-- **[BDeBDeS14, (3.6)], p. 8**: `B₀ = (2/m)(1/σ_{m+1})(x̲/x₀^m)
₂F₁(m/2, (m + 1)/2; m/2 + 1; −|x̲|²/x₀²)`, in each coordinate, for `|x̲| < x₀`, `m ≥ 2`. -/
theorem formula_3_6 {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ‖x‖ < t) :
    chainKernelB 0 j (x, t) = ((2 / m * (1 / sphereAreaHS m) * (x j / t ^ m) *
      ordinaryHypergeometric ((m : ℝ) / 2) (((m : ℝ) + 1) / 2) ((m : ℝ) / 2 + 1)
        (-(‖x‖ ^ 2 / t ^ 2)) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, (3.6)], p. 8**, for every `x̲`, in Pfaff's form: `B₀ = (2/m)(1/σ_{m+1})
(x̲/|x|^m) ₂F₁(1/2, m/2; m/2 + 1; |x̲|²/|x|²)`; so `B₀(x₀, 0) = 0`, `m ≥ 2`. -/
theorem formula_3_6_pfaff {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelB 0 j (x, t) = ((2 / m * (1 / sphereAreaHS m) * (x j / √(t ^ 2 + ‖x‖ ^ 2) ^ m) *
      ordinaryHypergeometric (1 / 2 : ℝ) ((m : ℝ) / 2) ((m : ℝ) / 2 + 1)
        (‖x‖ ^ 2 / (t ^ 2 + ‖x‖ ^ 2)) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §3], p. 8**: `B₀(x₀, 0) = 0`. -/
theorem section_3_B_zero_axis {m : ℕ} (j : Fin m) (t : ℝ) :
    chainKernelB 0 j ((0 : EuclideanSpace ℝ (Fin m)), t) = 0 := sorry

/-- **[BDeBDeS14, (3.5)], p. 8**: `B₀ = (2/σ_{m+1})(x̲/|x̲|^m)F_m(|x̲|/x₀)`, in each coordinate,
with `F_m(v) = ∫₀^v η^{m−1}(1 + η²)^{−(m+1)/2} dη` ((3.4)), `m ≥ 2`, `x̲ ≠ 0`. -/
theorem formula_3_5 {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelB 0 j (x, t) =
      ((2 / sphereAreaHS m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §3], p. 8**: `F_m(+∞) = (√π/2)Γ(m/2)/Γ((m + 1)/2)`. -/
theorem section_3_F_infty {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (upPotF m) atTop (𝓝 (Real.sqrt Real.pi * Real.Gamma ((m : ℝ) / 2) /
      (2 * Real.Gamma (((m : ℝ) + 1) / 2)))) := sorry

/-- **[BDeBDeS14, (3.7)], p. 8**: `b₀ = lim_{x₀→0+} B₀ = (1/π)(1/σ_m)U*_{−m+1}`, the limit read
through every `ℓ` against every Schwartz function, in each coordinate, `m ≥ 2`. -/
theorem formula_3_7 {m : ℕ} (hm : 2 ≤ m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (j : Fin m) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m 0 ChainCoeff.b (x, t)) * φ x) (𝓝[>] 0)
      (𝓝 (chainDist m 0 0 ChainCoeff.b ℓ φ)) ∧
    chainDist m 0 0 ChainCoeff.b = vectorCl m (chainDistB 0 0) ∧
    chainDistB (m := m) 0 0 j =
      ((1 / Real.pi * (1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 1) := sorry

/-- **[BDeBDeS14, (3.8)], p. 8**: `a₀ = lim_{x₀→0+} A₀ = −(2/(m − 1))(1/σ_{m+1})T*_{−m+1}`,
`m ≥ 2`. -/
theorem formula_3_8 {m : ℕ} (hm : 2 ≤ m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m 0 ChainCoeff.a (x, t)) * φ x) (𝓝[>] 0)
      (𝓝 (chainDist m 0 0 ChainCoeff.a ℓ φ)) ∧
    chainDist m 0 0 ChainCoeff.a = scalarCl m (chainDistA 0 0) ∧
    chainDistA (m := m) 0 0 = ((-(2 / ((m : ℝ) - 1)) * (1 / sphereAreaHS m) : ℝ) : ℂ) •
      tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 1) := sorry

/-! ### §4: the downstream potentials -/

/-- **[BDeBDeS14, (4.1)], p. 9**: `A_{−1} = P = (2/σ_{m+1}) x₀/|x|^{m+1}` and
`B_{−1} = Q = −(2/σ_{m+1}) x̲/|x|^{m+1}`, in each coordinate. -/
theorem formula_4_1 {m : ℕ} {t : ℝ} (ht : 0 < t) (j : Fin m) (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelA (-1) (x, t) =
        ((2 / sphereAreaHS m * t / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-1) j (x, t) =
        ((-(2 / sphereAreaHS m * x j / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2)) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §4.1], p. 10**: `C_{−1} = ½A_{−1} + ½ē₀B_{−1}`, and the boundary values
`a_{−1} = δ = (2/σ_m)T*_{−m}`, `b_{−1} = H = −(2/σ_{m+1})U*_{−m}`. -/
theorem section_4_1_boundary_values {m : ℕ} (hm : 0 < m) (j : Fin m) :
    chainDistA (m := m) (-1) 0 = TemperedDistribution.delta 0 ∧
      chainDistA (m := m) (-1) 0 =
        ((2 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ)) ∧
      chainDistB (m := m) (-1) 0 j = ((-(2 / sphereAreaHS m) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ)) := sorry

/-- **[BDeBDeS14, (4.2)], p. 11**: `∂_{x₀}A_{−1} + ∂B_{−1} = 0`, `∂_{x₀}B_{−1} + ∂A_{−1} = 0`. -/
theorem formula_4_2 {m : ℕ} (hm : 0 < m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (chainKernel m (-1) ChainCoeff.a) q (0, 1) +
        spatialDiracHS (chainKernel m (-1) ChainCoeff.b) q = 0 ∧
      fderiv ℝ (chainKernel m (-1) ChainCoeff.b) q (0, 1) +
        spatialDiracHS (chainKernel m (-1) ChainCoeff.a) q = 0 := sorry

/-- **[BDeBDeS14, (4.3)], p. 11**: `D̄C_{−1} = ∂_{x₀}C_{−1} = −ē₀∂C_{−1}`, each `C_{−2}`. -/
theorem formula_4_3 {m : ℕ} (hm : 0 < m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.c) q = chainKernel m (-2) ChainCoeff.c q ∧
      fderiv ℝ (chainKernel m (-1) ChainCoeff.c) q (0, 1) = chainKernel m (-2) ChainCoeff.c q ∧
      cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m (-1) ChainCoeff.c) q) =
        chainKernel m (-2) ChainCoeff.c q := sorry

/-- **[BDeBDeS14, (4.4)], p. 11**: `D̄A_{−1} = D̄(ē₀B_{−1}) = D̄C_{−1} = C_{−2}`. -/
theorem formula_4_4 {m : ℕ} (hm : 0 < m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.a) q = chainKernel m (-2) ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel m (-1) ChainCoeff.e0b) q =
        chainKernel m (-2) ChainCoeff.c q := sorry

/-- **[BDeBDeS14, §4.1], p. 11**: `A_{−2} = ∂_{x₀}A_{−1} = −∂B_{−1}`,
`B_{−2} = ∂_{x₀}B_{−1} = −∂A_{−1}`. -/
theorem section_4_1_A_neg_two {m : ℕ} (hm : 0 < m) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    (fderiv ℝ (chainKernel m (-1) ChainCoeff.a) q (0, 1) = chainKernel m (-2) ChainCoeff.a q ∧
      -spatialDiracHS (chainKernel m (-1) ChainCoeff.b) q = chainKernel m (-2) ChainCoeff.a q) ∧
    (fderiv ℝ (chainKernel m (-1) ChainCoeff.b) q (0, 1) = chainKernel m (-2) ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel m (-1) ChainCoeff.a) q = chainKernel m (-2) ChainCoeff.b q) := sorry

/-- **[BDeBDeS14, (4.5)], p. 11**: `A_{−2} = (2/σ_{m+1})(−m x₀² + |x̲|²)/|x|^{m+3}`,
`B_{−2} = (m + 1)(2/σ_{m+1}) x₀x̲/|x|^{m+3}`, in each coordinate. -/
theorem formula_4_5 {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelA (-2) (x, t) = ((2 / sphereAreaHS m * (‖x‖ ^ 2 - m * t ^ 2) *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 3) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-2) j (x, t) = ((2 / sphereAreaHS m * ((m : ℝ) + 1) * t * x j *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 3) / 2) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §4.1], p. 11**: `a_{−2} = −(4π/σ_{m+1})T*_{−m−1}` and
`b_{−2} = (2m/σ_m)U*_{−m−1}`, the limits of `A_{−2}`, `B_{−2}`. -/
theorem section_4_1_boundary_values_neg_two {m : ℕ} (hm : 0 < m) (j : Fin m) :
    chainDistA (m := m) (-2) 0 = ((-(4 * Real.pi / sphereAreaHS m) : ℝ) : ℂ) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 1) ∧
      chainDistB (m := m) (-2) 0 j =
        ((2 * m / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) - 1) := sorry

/-- **[BDeBDeS14, §4.1], p. 11**: the Poisson recovery `A_{−2} = a_{−2} ∗ A_{−1} = b_{−2} ∗ B_{−1}`
and `B_{−2} = a_{−2} ∗ B_{−1} = b_{−2} ∗ A_{−1}`, at every `x₀ > 0`. -/
theorem section_4_1_recovery {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m (-2) t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m (-2) t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m (-2) t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m (-2) t ChainCoeff.b)) := sorry

/-- **[BDeBDeS14, Lemma 4.1 (i)], p. 12**: `−∂a_{−1} = b_{−2}`, `−∂b_{−1} = a_{−2}`,
`−ē₀∂c_{−1} = c_{−2}`. -/
theorem lemma_4_1_i {m : ℕ} (hm : 0 < m) :
    (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.a) ℓ) =
        chainDist m (-2) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.b) ℓ) =
        chainDist m (-2) 0 ChainCoeff.a ∧
      cliffordMulLeftDist (conjGenZero m)
          (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.c) ℓ) =
        chainDist m (-2) 0 ChainCoeff.c := sorry

/-- **[BDeBDeS14, Lemma 4.1 (ii)], p. 12**: `H[a_{−2}] = b_{−2}`, `H[b_{−2}] = a_{−2}`,
`ē₀H[c_{−2}] = c_{−2}`, `H[T] = b_{−1} ∗ T`, `ē₀H = ē₀b_{−1}`. -/
theorem lemma_4_1_ii {m : ℕ} (hm : 0 < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-2) 0 ChainCoeff.a) (chainDist m (-2) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-2) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.e0b)
        (chainDist m (-2) 0 ChainCoeff.c) (chainDist m (-2) 0 ChainCoeff.c) := sorry

/-- **[BDeBDeS14, Lemma 4.1 (iii)], p. 12**: `c_{−1} ∗ a_{−2} = c_{−1} ∗ ē₀b_{−2} =
c_{−1} ∗ c_{−2} = c_{−2}`. -/
theorem lemma_4_1_iii {m : ℕ} (hm : 0 < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m (-2) 0 ChainCoeff.a) (chainDist m (-2) 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m (-2) 0 ChainCoeff.e0b) (chainDist m (-2) 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m (-2) 0 ChainCoeff.c) (chainDist m (-2) 0 ChainCoeff.c) := sorry

/-- **[BDeBDeS14, (4.6)], p. 13**: the commutative schemes: `−∂A_{−1} = B_{−2}`,
`−∂a_{−1} = b_{−2}` (`a_{−1} = δ`), and `−∂B_{−1} = A_{−2}`, `−∂b_{−1} = a_{−2}` (`b_{−1} = H`);
the vertical arrows are the limits `x₀ → 0+` (`tendsto_integral_chainKernel`). -/
theorem formula_4_6 {m : ℕ} (hm : 0 < m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (-spatialDiracHS (chainKernel m (-1) ChainCoeff.a) q = chainKernel m (-2) ChainCoeff.b q ∧
      (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.a) ℓ) =
        chainDist m (-2) 0 ChainCoeff.b) ∧
    (-spatialDiracHS (chainKernel m (-1) ChainCoeff.b) q = chainKernel m (-2) ChainCoeff.a q ∧
      (fun ℓ => -chainDiracDist (chainDist m (-1) 0 ChainCoeff.b) ℓ) =
        chainDist m (-2) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS14, Proposition 4.1 (i)], p. 13**: `a₀ ∗ A_{−2} = A_{−1} = b₀ ∗ B_{−2}`, convolutions
in `x̲`, at every `x₀ > 0`, `m ≥ 2`. -/
theorem proposition_4_1_i {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m (-2) t ChainCoeff.a) (chainDist m (-1) t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m (-2) t ChainCoeff.b) (chainDist m (-1) t ChainCoeff.a) := sorry

/-- **[BDeBDeS14, Proposition 4.1 (ii)], p. 13**: `a₀ ∗ B_{−2} = B_{−1} = b₀ ∗ A_{−2}`. -/
theorem proposition_4_1_ii {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m (-2) t ChainCoeff.b) (chainDist m (-1) t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m (-2) t ChainCoeff.a) (chainDist m (-1) t ChainCoeff.b) := sorry

/-- **[BDeBDeS14, Proposition 4.1 (iii)], p. 13**, corrected: `a₀ ∗ C_{−2} = C_{−1} =
ē₀b₀ ∗ C_{−2}`; the printed `b₀ ∗ C_{−2} = C_{−1}` fails (`proposition_4_1_iii_printed`). -/
theorem proposition_4_1_iii {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m (-2) t ChainCoeff.c) (chainDist m (-1) t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.e0b)
        (chainDist m (-2) t ChainCoeff.c) (chainDist m (-1) t ChainCoeff.c) := sorry

/-- **[BDeBDeS14, Proposition 4.1 (iv)], p. 13**, corrected: `c₀ ∗ A_{−2} = c₀ ∗ ē₀B_{−2} =
c₀ ∗ C_{−2} = C_{−1}`; the printed `c₀ ∗ B_{−2} = C_{−1}` fails (`proposition_4_1_iv_printed`). -/
theorem proposition_4_1_iv {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m (-2) t ChainCoeff.a) (chainDist m (-1) t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m (-2) t ChainCoeff.e0b) (chainDist m (-1) t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m (-2) t ChainCoeff.c) (chainDist m (-1) t ChainCoeff.c) := sorry

/-- **[BDeBDeS14, (4.7)], p. 15**: for `k = 1, 2, …`, `A_{−k−1} = ∂_{x₀}A_{−k} = −∂B_{−k}`,
`B_{−k−1} = ∂_{x₀}B_{−k} = −∂A_{−k}`. -/
theorem formula_4_7 {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (fderiv ℝ (chainKernel m (-(k : ℤ)) ChainCoeff.a) q (0, 1) =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.a q ∧
      -spatialDiracHS (chainKernel m (-(k : ℤ)) ChainCoeff.b) q =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.a q) ∧
    (fderiv ℝ (chainKernel m (-(k : ℤ)) ChainCoeff.b) q (0, 1) =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel m (-(k : ℤ)) ChainCoeff.a) q =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.b q) := sorry

/-- **[BDeBDeS14, §4.2], p. 15**: for `k = 1, 2, …`, `D̄A_{−k} = D̄(ē₀B_{−k}) = C_{−k−1}`, and
`C_{−k−1} = ∂_{x₀}C_{−k} = (−ē₀∂)C_{−k}`. -/
theorem section_4_2_potentials {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (cauchyRiemannConjHS (chainKernel m (-(k : ℤ)) ChainCoeff.a) q =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel m (-(k : ℤ)) ChainCoeff.e0b) q =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.c q) ∧
    (cauchyRiemannConjHS (chainKernel m (-(k : ℤ)) ChainCoeff.c) q =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.c q ∧
      fderiv ℝ (chainKernel m (-(k : ℤ)) ChainCoeff.c) q (0, 1) =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.c q ∧
      cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m (-(k : ℤ)) ChainCoeff.c) q) =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.c q) := sorry

/-- **[BDeBDeS14, §§4.2, 5.4], pp. 15, 31**: the boundary values in the families `T*`, `U*`:
`a_k = ((−2π)^{−k−1}/N(−k − 1))T*_{−m+k+1}` and
`b_k = −((−2π)^{−k−1}/N(−k))U*_{−m+k+1}`, `N(λ) = π^{(λ+m)/2}/Γ((λ + m)/2)`, for every integer `k`
with `k + 1 < m`, in each coordinate. -/
theorem section_4_2_boundary_values {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) (j : Fin m) :
    chainDistA (m := m) k 0 = ((((-(2 * Real.pi)) ^ (-k - 1) : ℝ) : ℂ) /
        radialNormalizer (EuclideanSpace ℝ (Fin m)) ((-k - 1 : ℤ) : ℂ)) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + k + 1) ∧
      chainDistB (m := m) k 0 j = (-((((-(2 * Real.pi)) ^ (-k - 1) : ℝ) : ℂ) /
        radialNormalizer (EuclideanSpace ℝ (Fin m)) ((-k : ℤ) : ℂ))) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + k + 1) := sorry

/-- **[BDeBDeS14, Lemma 4.2 (i)], p. 15**: for `k = 1, 2, …`, `−∂a_{−k} = b_{−k−1}`,
`−∂b_{−k−1} = a_{−k−2}`. -/
theorem lemma_4_2_i {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) :
    (fun ℓ => -chainDiracDist (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) ℓ) =
        chainDist m (-(k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m (-(k : ℤ) - 1) 0 ChainCoeff.b) ℓ) =
        chainDist m (-(k : ℤ) - 2) 0 ChainCoeff.a := sorry

/-- **[BDeBDeS14, Lemma 4.2 (ii)], p. 15**: `H[a_{−k}] = b_{−k}`, `H[b_{−k}] = a_{−k}`. -/
theorem lemma_4_2_ii {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS14, Lemma 4.2 (iii)], p. 15**: `a_{−j} ∗ a_{−k} = a_{−j−k+1}`,
`a_{−j} ∗ b_{−k} = b_{−j} ∗ a_{−k} = b_{−j−k+1}`, `b_{−j} ∗ b_{−k} = a_{−j−k+1}`. -/
theorem lemma_4_2_iii {m : ℕ} (hm : 0 < m) (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.b)) := sorry

/-- **[BDeBDeS14, (4.8)], p. 16**: `H[A_{−k}] = B_{−k}`, `H[B_{−k}] = A_{−k}`:
`b_{−1} ∗ A_{−k} = B_{−k}`, `b_{−1} ∗ B_{−k} = A_{−k}`, at every `x₀ > 0`. -/
theorem formula_4_8 {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) t ChainCoeff.a) (chainDist m (-(k : ℤ)) t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) t ChainCoeff.b) (chainDist m (-(k : ℤ)) t ChainCoeff.a) := sorry

/-- **[BDeBDeS14, (4.9)], p. 16**: `a_{−1} ∗ A_{−k} = A_{−k}`, `a_{−1} ∗ B_{−k} = B_{−k}`. -/
theorem formula_4_9 {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) t ChainCoeff.a) (chainDist m (-(k : ℤ)) t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) t ChainCoeff.b) (chainDist m (-(k : ℤ)) t ChainCoeff.b) := sorry

/-- **[BDeBDeS14, (4.10)], p. 16**: the commutative scheme `−∂A_{−k} = B_{−k−1}`,
`−∂B_{−k−1} = A_{−k−2}` and `−∂a_{−k} = b_{−k−1}`, `−∂b_{−k−1} = a_{−k−2}`; the vertical arrows are
the limits `x₀ → 0+`. -/
theorem formula_4_10 {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (-spatialDiracHS (chainKernel m (-(k : ℤ)) ChainCoeff.a) q =
        chainKernel m (-(k : ℤ) - 1) ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel m (-(k : ℤ) - 1) ChainCoeff.b) q =
        chainKernel m (-(k : ℤ) - 2) ChainCoeff.a q) ∧
    ((fun ℓ => -chainDiracDist (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) ℓ) =
        chainDist m (-(k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m (-(k : ℤ) - 1) 0 ChainCoeff.b) ℓ) =
        chainDist m (-(k : ℤ) - 2) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS14, Proposition 4.2], p. 16**: for `k = 1, 2, …` and `j = 0, 1, …`, (i)
`b_{−j−1} ∗ A_{−k} = B_{−k−j}`, (ii) `b_{−j−1} ∗ B_{−k} = A_{−k−j}`, (iii)
`a_{−j−1} ∗ A_{−k} = A_{−k−j}`, (iv) `a_{−j−1} ∗ B_{−k} = B_{−k−j}`, at every `x₀ > 0`. -/
theorem proposition_4_2 {m : ℕ} (hm : 0 < m) (j k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-(j : ℤ) - 1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) t ChainCoeff.a) (chainDist m (-(k : ℤ) - j) t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-(j : ℤ) - 1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) t ChainCoeff.b) (chainDist m (-(k : ℤ) - j) t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-(j : ℤ) - 1) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) t ChainCoeff.a) (chainDist m (-(k : ℤ) - j) t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1))
        (chainDist m (-(j : ℤ) - 1) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) t ChainCoeff.b) (chainDist m (-(k : ℤ) - j) t ChainCoeff.b)) := sorry

/-- **[BDeBDeS14, §4.3], pp. 18–20**: the downstream potentials in closed form, for `n = 0, 1, …`,
`A_{−n−1} = (2/σ_{m+1})p_n(x₀)/|x|^{m+2n+1}`, `B_{−n−1} = (2/σ_{m+1})x̲ q_n(x₀)/|x|^{m+2n+1}`,
`p₀ = X`, `q₀ = −1`, `p_{n+1} = (X² + |x̲|²)p_n′ − (m + 2n + 1)X p_n`, in each coordinate. -/
theorem section_4_3 {m : ℕ} (hm : 0 < m) (n : ℕ) {t : ℝ} (ht : 0 < t) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelA (-((n : ℤ) + 1)) (x, t) = ((2 / sphereAreaHS m *
        (downPoly m (‖x‖ ^ 2) Polynomial.X n).eval t *
          (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-((n : ℤ) + 1)) j (x, t) = ((2 / sphereAreaHS m * x j *
        (downPoly m (‖x‖ ^ 2) (Polynomial.C (-1)) n).eval t *
          (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: `A_{−3} = (2/σ_{m+1})(m(m + 1)x₀³ − 3(m + 1)x₀|x̲|²)/|x|^{m+5}`,
`A_{−4}`, `B_{−3}`, `B_{−4}` likewise. -/
theorem section_4_3_explicit {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelA (-3) (x, t) = ((2 / sphereAreaHS m * (m * (m + 1) * t ^ 3 -
        3 * (m + 1) * t * ‖x‖ ^ 2) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 5) / 2) : ℝ) : ℂ) ∧
      chainKernelA (-4) (x, t) = ((2 / sphereAreaHS m * (-(m * (m + 1) * (m + 2)) * t ^ 4 +
        6 * (m + 1) * (m + 2) * t ^ 2 * ‖x‖ ^ 2 - 3 * (m + 1) * ‖x‖ ^ 4) *
          (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 7) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-3) j (x, t) = ((2 / sphereAreaHS m * x j * ((m + 1) * (-((m + 2) * t ^ 2) +
        ‖x‖ ^ 2)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 5) / 2) : ℝ) : ℂ) ∧
      chainKernelB (-4) j (x, t) = ((2 / sphereAreaHS m * x j * ((m + 1) * (m + 3) * ((m + 2) *
        t ^ 3 - 3 * t * ‖x‖ ^ 2)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 7) / 2) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §4.3], p. 18**: the intertwined relations
`Q_k(x₀, |x̲|²) = (m + 2k − 1)P_k + ((x₀² + |x̲|²)/|x̲|²) x̲∂P_k` and
`P_{k+1}(x₀, |x̲|²) = (mx₀² − (2k − 1)|x̲|²)Q_{k−1} − (x₀² + |x̲|²) ∂Q_{k−1}x̲`, `k ≥ 1`, `u = |x̲|² ≠ 0`,
with `x̲∂P_k = −(kP_k − x₀∂_{x₀}P_k)` and `∂Q_{k−1}x̲ = −((k − 1)Q_{k−1} − x₀∂_{x₀}Q_{k−1})`. -/
theorem section_4_3_intertwined (m : ℕ) {u : ℝ} (hu : u ≠ 0) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (downPoly m u (Polynomial.C (-1)) k).eval t =
        ((m : ℝ) + 2 * k - 1) * (downPoly m u Polynomial.X (k - 1)).eval t +
          (t ^ 2 + u) / u * -((k : ℝ) * (downPoly m u Polynomial.X (k - 1)).eval t -
            t * (Polynomial.derivative (downPoly m u Polynomial.X (k - 1))).eval t) ∧
    (downPoly m u Polynomial.X k).eval t =
        ((m : ℝ) * t ^ 2 - (2 * k - 1) * u) * (downPoly m u (Polynomial.C (-1)) (k - 1)).eval t -
          (t ^ 2 + u) * -(((k : ℝ) - 1) * (downPoly m u (Polynomial.C (-1)) (k - 1)).eval t -
            t * (Polynomial.derivative (downPoly m u (Polynomial.C (-1)) (k - 1))).eval t) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: `P_k(t, u²) = u^k P̃_k(t/u)`, `Q_k(t, u²) = u^k Q̃_k(t/u)`, `P̃_k`,
`Q̃_k` the polynomials at `u = 1`, which satisfy the recurrences of `P_k`, `Q_k` with `u = 1`
(`downPoly m 1`); here `k = n + 1` for `P` and `k = n` for `Q`, `u ≠ 0`. -/
theorem section_4_3_homogeneity {m : ℕ} {u : ℝ} (hu : u ≠ 0) (n : ℕ) (t : ℝ) :
    (downPoly m (u ^ 2) Polynomial.X n).eval t =
        u ^ (n + 1) * (downPoly m 1 Polynomial.X n).eval (t / u) ∧
      (downPoly m (u ^ 2) (Polynomial.C (-1)) n).eval t =
        u ^ n * (downPoly m 1 (Polynomial.C (-1)) n).eval (t / u) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: the operator identity
`(1 + w²)∂_w + 2(α + 1)w = (1 + w²)^{−α}∂_w(1 + w²)^{α+1}`, on functions differentiable at `w`. -/
theorem section_4_3_operator_identity (α : ℝ) {f : ℝ → ℝ} {w : ℝ}
    (hf : DifferentiableAt ℝ f w) :
    (1 + w ^ 2) * deriv f w + 2 * (α + 1) * w * f w =
      (1 + w ^ 2) ^ (-α) * deriv (fun v => (1 + v ^ 2) ^ (α + 1) * f v) w := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: Rodrigues' formulas
`P̃_k(w) = −(1/(m − 1))(1 + w²)^{k+(m−1)/2}(∂_w)^k(1 + w²)^{−(m−1)/2}`, `k ≥ 1`, and
`Q̃_k(w) = −(1 + w²)^{k+(m+1)/2}(∂_w)^k(1 + w²)^{−(m+1)/2}`. -/
theorem section_4_3_rodrigues {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) (w : ℝ) :
    (downPoly m 1 Polynomial.X (k - 1)).eval w = -(1 / ((m : ℝ) - 1)) *
        (1 + w ^ 2) ^ ((k : ℝ) + ((m : ℝ) - 1) / 2) *
        iteratedDeriv k (fun w : ℝ => (1 + w ^ 2) ^ (-((m : ℝ) - 1) / 2)) w ∧
      (downPoly m 1 (Polynomial.C (-1)) k).eval w = -(1 + w ^ 2) ^ ((k : ℝ) + ((m : ℝ) + 1) / 2) *
        iteratedDeriv k (fun w : ℝ => (1 + w ^ 2) ^ (-((m : ℝ) + 1) / 2)) w := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: `P̃_k(w) = (−1)^{k+1}2^k i^k k! (1/(m − 1))
(Γ(−m − 2k + 2)/Γ(−m − k + 2)) (Γ(−m/2 + 3/2)/Γ(−m/2 + 3/2 − k)) C_k^{−k+1−m/2}(iw)`, `k ≥ 1`,
the `Γ`-ratios read as limits of `Γ(a + ε)/Γ(b + ε)`, `ε → 0`. -/
theorem section_4_3_P_tilde_gegenbauer {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 2 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 3 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ w : ℝ, (((downPoly m 1 Polynomial.X (k - 1)).eval w : ℝ) : ℂ) =
        (((-1) ^ (k + 1) * 2 ^ k * k.factorial * (1 / ((m : ℝ) - 1)) * ρ₁ * ρ₂ : ℝ) : ℂ) *
          Complex.I ^ k * ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) k).map
            (algebraMap ℝ ℂ)).eval (Complex.I * w) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: `Q̃_k(w) = (−1)^{k+1}2^k i^k k! (Γ(−m − 2k)/Γ(−m − k))
(Γ(−m/2 + 1/2)/Γ(−m/2 + 1/2 − k)) C_k^{−k−m/2}(iw)`, the `Γ`-ratios read as limits; at `k = 0`
it is `Q̃_0 = −1`, not the printed `Q̃_0 = 1` (`section_4_3_Q_tilde_zero_printed`). -/
theorem section_4_3_Q_tilde_gegenbauer {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + ε) / Real.Gamma (-(m : ℝ) - k + ε))
        (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 1 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ w : ℝ, (((downPoly m 1 (Polynomial.C (-1)) k).eval w : ℝ) : ℂ) =
        (((-1) ^ (k + 1) * 2 ^ k * k.factorial * ρ₁ * ρ₂ : ℝ) : ℂ) * Complex.I ^ k *
          ((gegenbauerPolynomial (-(k : ℝ) - (m : ℝ) / 2) k).map (algebraMap ℝ ℂ)).eval
            (Complex.I * w) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: `A_{−k} = (−1)^{k+1}(2^{k+1}/σ_{m+1}) k! (1/(m − 1))
(Γ(−m − 2k + 2)/Γ(−m − k + 2)) (Γ(−m/2 + 3/2)/Γ(−m/2 + 3/2 − k)) (|x̲|^k/|x|^{m+2k−1})
i^k C_k^{−k+1−m/2}(i x₀/|x̲|)`, the `Γ`-ratios read as limits, `k ≥ 1`, `m ≥ 2`, `x̲ ≠ 0`. -/
theorem section_4_3_gegenbauer_A {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 2 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 3 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : EuclideanSpace ℝ (Fin m)}, x ≠ 0 →
        chainKernelA (-(k : ℤ)) (x, t) =
          (((-1) ^ (k + 1) * 2 ^ (k + 1) / sphereAreaHS m * k.factorial * (1 / ((m : ℝ) - 1)) *
            ρ₁ * ρ₂ * (‖x‖ ^ k / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) : ℝ) : ℂ) *
          Complex.I ^ k * ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) k).map
            (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: `B_{−k} = (−1)^k(2^k/σ_{m+1})(k − 1)!
(Γ(−m − 2k + 2)/Γ(−m − k + 1)) (Γ(−m/2 + 1/2)/Γ(−m/2 + 3/2 − k)) (|x̲|^{k−1}x̲/|x|^{m+2k−1})
i^{k−1} C_{k−1}^{−k+1−m/2}(i x₀/|x̲|)`, in each coordinate, the `Γ`-ratios read as limits,
`k ≥ 1`, `m ≥ 2`, `x̲ ≠ 0`. -/
theorem section_4_3_gegenbauer_B {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) (j : Fin m) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : EuclideanSpace ℝ (Fin m)}, x ≠ 0 →
        chainKernelB (-(k : ℤ)) j (x, t) =
          (((-1) ^ k * 2 ^ k / sphereAreaHS m * (k - 1).factorial * ρ₁ * ρ₂ *
            (‖x‖ ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) : ℝ) : ℂ) *
          Complex.I ^ (k - 1) * ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) (k - 1)).map
            (algebraMap ℝ ℂ)).eval (Complex.I * (t / ‖x‖ : ℝ)) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**: `A_{−k} = −(2^{2k+1}/σ_{m+1})(1/(m − 1))
(Γ(−m − 2k + 2)/Γ(−m − k + 2)) (Γ(−m/2 + 3/2)/Γ(−m/2 + 3/2 − k)) (Γ(−m/2 + 1)/Γ(−m/2 − k + 1))
(x₀^k/|x|^{m+2k−1}) ₂F₁(−k/2, (1 − k)/2; m/2; −|x̲|²/x₀²)`, the `Γ`-ratios read as limits,
`k ≥ 1`, `m ≥ 2`, `x̲ ≠ 0`; the `₂F₁` terminates. -/
theorem section_4_3_hypergeometric_A {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ ρ₁ ρ₂ ρ₃ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 2 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 3 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 + ε) /
        Real.Gamma (-(m : ℝ) / 2 - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₃) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : EuclideanSpace ℝ (Fin m)}, x ≠ 0 →
        chainKernelA (-(k : ℤ)) (x, t) =
          ((-(2 ^ (2 * k + 1) / sphereAreaHS m) * (1 / ((m : ℝ) - 1)) * ρ₁ * ρ₂ * ρ₃ *
            (t ^ k / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
            ordinaryHypergeometric (-(k : ℝ) / 2) ((1 - (k : ℝ)) / 2) ((m : ℝ) / 2)
              (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**, corrected: `B_{−k} = −(2^{2k−1}/σ_{m+1})
(Γ(−m − 2k + 2)/Γ(−m − k + 1)) (Γ(−m/2 + 1/2)/Γ(−m/2 + 3/2 − k)) (Γ(−m/2)/Γ(−m/2 − k + 1))
(x₀^{k−1}x̲/|x|^{m+2k−1}) ₂F₁(−(k − 1)/2, 1 − k/2; m/2 + 1; −|x̲|²/x₀²)`, in each coordinate, the
`Γ`-ratios read as limits; the printed form fails (`section_4_3_hypergeometric_B_printed`). -/
theorem section_4_3_hypergeometric_B {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) (j : Fin m) :
    ∃ ρ₁ ρ₂ ρ₃ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₃) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : EuclideanSpace ℝ (Fin m)}, x ≠ 0 →
        chainKernelB (-(k : ℤ)) j (x, t) =
          ((-(2 ^ (2 * k - 1) / sphereAreaHS m) * ρ₁ * ρ₂ * ρ₃ *
            (t ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
            ordinaryHypergeometric (-((k : ℝ) - 1) / 2) (1 - (k : ℝ) / 2) ((m : ℝ) / 2 + 1)
              (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := sorry

/-! ### §5: the upstream potentials -/

/-- **[BDeBDeS14, (5.1)], p. 20**: `D̄A₀ = ½P + ½ē₀Q = C_{−1}`, `m ≥ 2`. -/
theorem formula_5_1 {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.a) q = chainKernel m (-1) ChainCoeff.c q := sorry

/-- **[BDeBDeS14, (5.2)], p. 20**: `D̄(ē₀B₀) = ½ē₀Q + ½P = C_{−1}`, `m ≥ 2`. -/
theorem formula_5_2 {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.e0b) q = chainKernel m (-1) ChainCoeff.c q := sorry

/-- **[BDeBDeS14, §5.1], p. 20**: `C_{−1} = D̄C₀ = ∂_{x₀}C₀ = (−ē₀∂)C₀`; `c₀ = ½a₀ + ½ē₀b₀`. -/
theorem section_5_1 {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    (cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.c) q = chainKernel m (-1) ChainCoeff.c q ∧
      fderiv ℝ (chainKernel m 0 ChainCoeff.c) q (0, 1) = chainKernel m (-1) ChainCoeff.c q ∧
      cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m 0 ChainCoeff.c) q) =
        chainKernel m (-1) ChainCoeff.c q) ∧
    chainDist m 0 0 ChainCoeff.c ℓ = (2⁻¹ : ℂ) • chainDist m 0 0 ChainCoeff.a ℓ +
      (2⁻¹ : ℂ) • chainDist m 0 0 ChainCoeff.e0b ℓ := sorry

/-- **[BDeBDeS14, Lemma 5.1 (i)–(iv)], p. 21**: `−∂a₀ = b_{−1} = H`, `−∂b₀ = a_{−1} = δ`,
`H[a₀] = b₀`, `H[b₀] = a₀`, `m ≥ 2`. -/
theorem lemma_5_1_i_iv {m : ℕ} (hm : 2 ≤ m) :
    ((fun ℓ => -chainDiracDist (chainDist m 0 0 ChainCoeff.a) ℓ) = chainDist m (-1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m 0 0 ChainCoeff.b) ℓ) =
        chainDist m (-1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 0 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 0 ChainCoeff.b) (chainDist m 0 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS14, Lemma 5.1 (v)–(vii)], p. 21**: `c_{−1} ∗ a₀ = c_{−1} ∗ ē₀b₀ = c_{−1} ∗ c₀ = c₀`,
`−ē₀∂c₀ = c_{−1}`, `ē₀H[c₀] = c₀`, `m ≥ 2`. -/
theorem lemma_5_1_v_vii {m : ℕ} (hm : 2 ≤ m) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 0 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.e0b) (chainDist m 0 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 0 ChainCoeff.c)) ∧
    cliffordMulLeftDist (conjGenZero m)
        (fun ℓ => -chainDiracDist (chainDist m 0 0 ChainCoeff.c) ℓ) =
        chainDist m (-1) 0 ChainCoeff.c ∧
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.e0b)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 0 ChainCoeff.c) := sorry

/-- **[BDeBDeS14, (5.3)], p. 22**: the commutative schemes `−∂A₀ = B_{−1}`, `−∂a₀ = b_{−1} = H`
and `−∂B₀ = A_{−1}`, `−∂b₀ = a_{−1} = δ`, `m ≥ 2`. -/
theorem formula_5_3 {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (-spatialDiracHS (chainKernel m 0 ChainCoeff.a) q = chainKernel m (-1) ChainCoeff.b q ∧
      (fun ℓ => -chainDiracDist (chainDist m 0 0 ChainCoeff.a) ℓ) =
        chainDist m (-1) 0 ChainCoeff.b) ∧
    (-spatialDiracHS (chainKernel m 0 ChainCoeff.b) q = chainKernel m (-1) ChainCoeff.a q ∧
      (fun ℓ => -chainDiracDist (chainDist m 0 0 ChainCoeff.b) ℓ) =
        chainDist m (-1) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS14, Lemma 5.2], p. 22**: (i) `A₀ = a₀ ∗ A_{−1} = b₀ ∗ B_{−1}`, (ii)
`B₀ = b₀ ∗ A_{−1} = a₀ ∗ B_{−1}`, (iii) `H ∗ A₀ = B₀ = A₀ ∗ H`, (iv) `H ∗ B₀ = A₀ = B₀ ∗ H`, at
every `x₀ > 0`, `m ≥ 2`. -/
theorem lemma_5_2 {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m 0 t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m 0 t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m 0 t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m 0 t ChainCoeff.b))) ∧
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 t ChainCoeff.a) (chainDist m 0 t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m 0 t ChainCoeff.b)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 t ChainCoeff.b) (chainDist m 0 t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ChainCoeff.b)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m 0 t ChainCoeff.a))) := sorry

/-- **[BDeBDeS14, Lemma 5.3], p. 22**: (i) `C₀ = C_{−1} ∗ a₀ = C_{−1} ∗ ē₀b₀ = C_{−1} ∗ c₀`,
(ii) `C₀ = A_{−1} ∗ c₀ = ē₀B_{−1} ∗ c₀`, at every `x₀ > 0`, `m ≥ 2`. -/
theorem lemma_5_3 {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 0 t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.e0b) (chainDist m 0 t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 t ChainCoeff.c)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.a)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.e0b)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 t ChainCoeff.c)) := sorry

/-- **[BDeBDeS14, Proposition 5.1 (i)], p. 23**, for `f = δ`, corrected:
`D̄A₀ = D̄(ē₀B₀) = D̄C₀ = C_{−1}`; the printed `D̄B₀ = C_{−1}` fails
(`proposition_5_1_i_printed`). -/
theorem proposition_5_1_i {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.a) q = chainKernel m (-1) ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.e0b) q = chainKernel m (-1) ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.c) q = chainKernel m (-1) ChainCoeff.c q := sorry

/-- **[BDeBDeS14, Proposition 5.1 (ii)], p. 23**, for `f = δ`, corrected: `A₀ → a₀`, `B₀ → b₀`,
`C₀ → c₀` as `x₀ → 0+`, and `c₀ = a₀ ∗ c_{−1} = ē₀b₀ ∗ c_{−1}` (`AS = c_{−1} ∗`); the printed
`c₀ = ē₀b₀` fails (`proposition_5_1_ii_printed`). -/
theorem proposition_5_1_ii {m : ℕ} (hm : 2 ≤ m) (X : ChainCoeff)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernel m 0 X (x, t)) * φ x) (𝓝[>] 0)
        (𝓝 (chainDist m 0 0 X ℓ φ)) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.c) (chainDist m 0 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.e0b)
        (chainDist m (-1) 0 ChainCoeff.c) (chainDist m 0 0 ChainCoeff.c) := sorry

/-- **[BDeBDeS14, Proposition 5.1 (ii)], p. 23**, the kernels: `a₀ = −(−Δ)^{−1/2}`, its Fourier
symbol `−(2π|ξ|)^{−1}` that of `−(−Δ)^{−1/2}`, and `b₀ = −E`, `E = −(1/σ_m)x̲/|x̲|^m` the
fundamental solution of `∂`, in each coordinate, `m ≥ 2`. -/
theorem proposition_5_1_ii_kernels {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    IsFunctionDist (𝓕 (chainDistA (m := m) 0 0)) (fun ξ => -((((2 * Real.pi * ‖ξ‖)⁻¹ : ℝ)) : ℂ)) ∧
      IsFunctionDist (chainDistB (m := m) 0 0 j) fun x =>
        (((1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) * (x j / ‖x‖ ^ m) : ℝ) :
          ℂ) := sorry

/-- **[BDeBDeS14, Proposition 5.1 (iii)], p. 23**, for `f = δ`: `ē₀H[c₀] = c₀`. -/
theorem proposition_5_1_iii {m : ℕ} (hm : 2 ≤ m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.e0b)
      (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 0 ChainCoeff.c) := sorry

/-- **[BDeBDeS14, Proposition 5.1 (iv)], p. 23**, for `f = δ`, the convolutions with the Cauchy
kernel and the Poisson kernel: `C₀ = C_{−1} ∗ a₀ = C_{−1} ∗ ē₀b₀ = C_{−1} ∗ c₀` and
`C₀ = P[c₀] = A_{−1} ∗ c₀`, at every `x₀ > 0`, `m ≥ 2`. -/
theorem proposition_5_1_iv {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 0 t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.e0b) (chainDist m 0 t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 t ChainCoeff.c)) ∧
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.a)
      (chainDist m 0 0 ChainCoeff.c) (chainDist m 0 t ChainCoeff.c) := sorry

/-- **[BDeBDeS14, Proposition 5.1 (iv)], p. 23**, the inner convolutions: `b₀ ∗ H = a₀` (so
`C₀ = C_{−1}[b₀ ∗ H]`) and `a₀ ∗ ē₀H = ē₀b₀` (so `C₀ = C_{−1}[a₀ ∗ ē₀H]`), `m ≥ 2`. -/
theorem proposition_5_1_iv_inner {m : ℕ} (hm : 2 ≤ m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m 0 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.e0b) (chainDist m 0 0 ChainCoeff.e0b) := sorry

/-- **[BDeBDeS14, Proposition 5.1 (iv)], p. 23**, the analytic signal `AS = c_{−1} ∗`:
`C₀ = A₀[AS] = A₀ ∗ c_{−1}` and `C₀ = ē₀B₀[AS] = ē₀B₀ ∗ c_{−1}`, at every `x₀ > 0`, `m ≥ 2`. -/
theorem proposition_5_1_iv_AS {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.c) (chainDist m 0 t ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 t ChainCoeff.e0b)
        (chainDist m (-1) 0 ChainCoeff.c) (chainDist m 0 t ChainCoeff.c) := sorry

/-- **[BDeBDeS14, §5.2], p. 24**: the definitions as theorems, at every `x₀ > 0`, `m ≥ 3`:
`A₁ = a₀ ∗ A₀ = b₀ ∗ B₀`, `B₁ = a₀ ∗ B₀ = b₀ ∗ A₀`. -/
theorem section_5_2_definitions {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 0 t ChainCoeff.a) (chainDist m 1 t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 0 t ChainCoeff.b) (chainDist m 1 t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 0 t ChainCoeff.b) (chainDist m 1 t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 0 t ChainCoeff.a) (chainDist m 1 t ChainCoeff.b)) := sorry

/-- **[BDeBDeS14, (5.4)–(5.7)], p. 24**: `∂_{x₀}A₁ = A₀` (5.4), `∂_{x₀}B₁ = B₀` (5.5),
`−∂A₁ = B₀` (5.6), `−∂B₁ = A₀` (5.7), `m ≥ 3`. -/
theorem formula_5_4_to_5_7 {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    (fderiv ℝ (chainKernel m 1 ChainCoeff.a) q (0, 1) = chainKernel m 0 ChainCoeff.a q ∧
      -spatialDiracHS (chainKernel m 1 ChainCoeff.b) q = chainKernel m 0 ChainCoeff.a q) ∧
    (fderiv ℝ (chainKernel m 1 ChainCoeff.b) q (0, 1) = chainKernel m 0 ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel m 1 ChainCoeff.a) q = chainKernel m 0 ChainCoeff.b q) := sorry

/-- **[BDeBDeS14, §5.2], p. 24**: `C₁ = ½A₁ + ½ē₀B₁` is monogenic, `D̄C₁ = ∂_{x₀}C₁ = (−ē₀∂)C₁ =
C₀`, and `H[A₁] = B₁`, `H[B₁] = A₁`, at every `x₀ > 0`, `m ≥ 3`. -/
theorem section_5_2_C_one {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    IsMonogenicHS (chainKernel m 1 ChainCoeff.c) {q | 0 < q.2} ∧
    (cauchyRiemannConjHS (chainKernel m 1 ChainCoeff.c) q = chainKernel m 0 ChainCoeff.c q ∧
      fderiv ℝ (chainKernel m 1 ChainCoeff.c) q (0, 1) = chainKernel m 0 ChainCoeff.c q ∧
      cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m 1 ChainCoeff.c) q) =
        chainKernel m 0 ChainCoeff.c q) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 q.2 ChainCoeff.a) (chainDist m 1 q.2 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 q.2 ChainCoeff.b) (chainDist m 1 q.2 ChainCoeff.a)) := sorry

/-- **[BDeBDeS14, (5.8)], p. 25**: `a₁ = a₀ ∗ a₀ = b₀ ∗ b₀ = (1/π)(1/σ_m)(1/(m − 2))T*_{−m+2}`
and `b₁ = a₀ ∗ b₀ = b₀ ∗ a₀ = −(1/π)(1/σ_{m+1})(1/(m − 1))U*_{−m+2}`, the limits of `A₁`, `B₁`,
`m ≥ 3`. -/
theorem formula_5_8 {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 1 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 0 0 ChainCoeff.b) (chainDist m 1 0 ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 0 0 ChainCoeff.b) (chainDist m 1 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 1 0 ChainCoeff.b))) ∧
    chainDistA (m := m) 1 0 = ((1 / Real.pi * (1 / (2 * Real.pi ^ ((m : ℝ) / 2) /
        Real.Gamma ((m : ℝ) / 2))) * (1 / ((m : ℝ) - 2)) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2) ∧
    chainDistB (m := m) 1 0 j = ((-(1 / Real.pi * (1 / sphereAreaHS m) * (1 / ((m : ℝ) - 1))) :
        ℝ) : ℂ) • uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2) := sorry

/-- **[BDeBDeS14, Lemma 5.4], p. 25**: (i) `−∂a₁ = b₀`, `−∂b₁ = a₀`, `−ē₀∂c₁ = c₀`; (ii)
`H[a₁] = b₁`, `H[b₁] = a₁`, `ē₀H[c₁] = c₁`; (iii) `c_{−1} ∗ a₁ = c_{−1} ∗ ē₀b₁ = c_{−1} ∗ c₁ = c₁`;
(iv) `a₀ ∗ c₀ = c₀ ∗ a₀ = c₁`, `ē₀b₀ ∗ c₀ = c₀ ∗ ē₀b₀ = c₁`, `m ≥ 3`. -/
theorem lemma_5_4 {m : ℕ} (hm : 3 ≤ m) :
    ((fun ℓ => -chainDiracDist (chainDist m 1 0 ChainCoeff.a) ℓ) = chainDist m 0 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m 1 0 ChainCoeff.b) ℓ) = chainDist m 0 0 ChainCoeff.a ∧
      cliffordMulLeftDist (conjGenZero m)
          (fun ℓ => -chainDiracDist (chainDist m 1 0 ChainCoeff.c) ℓ) =
        chainDist m 0 0 ChainCoeff.c) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 0 ChainCoeff.a) (chainDist m 1 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 0 ChainCoeff.b) (chainDist m 1 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.e0b)
        (chainDist m 1 0 ChainCoeff.c) (chainDist m 1 0 ChainCoeff.c)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 1 0 ChainCoeff.a) (chainDist m 1 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 1 0 ChainCoeff.e0b) (chainDist m 1 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 1 0 ChainCoeff.c) (chainDist m 1 0 ChainCoeff.c)) ∧
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 1 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 1 0 ChainCoeff.c)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.e0b)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 1 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m 0 0 ChainCoeff.e0b) (chainDist m 1 0 ChainCoeff.c))) := sorry

/-- **[BDeBDeS14, Lemma 5.5], p. 26**: (i) `A₁ = a₁ ∗ A_{−1} = b₁ ∗ B_{−1}`, (ii)
`B₁ = a₁ ∗ B_{−1} = b₁ ∗ A_{−1}`, at every `x₀ > 0`, `m ≥ 3`. -/
theorem lemma_5_5 {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m 1 t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m 1 t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m 1 t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m 1 t ChainCoeff.b)) := sorry

/-- **[BDeBDeS14, (5.9)], p. 26**: the commutative schemes `−∂A₁ = B₀`, `−∂a₁ = b₀` and
`−∂B₁ = A₀`, `−∂b₁ = a₀`, `m ≥ 3`. -/
theorem formula_5_9 {m : ℕ} (hm : 3 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    (-spatialDiracHS (chainKernel m 1 ChainCoeff.a) q = chainKernel m 0 ChainCoeff.b q ∧
      (fun ℓ => -chainDiracDist (chainDist m 1 0 ChainCoeff.a) ℓ) =
        chainDist m 0 0 ChainCoeff.b) ∧
    (-spatialDiracHS (chainKernel m 1 ChainCoeff.b) q = chainKernel m 0 ChainCoeff.a q ∧
      (fun ℓ => -chainDiracDist (chainDist m 1 0 ChainCoeff.b) ℓ) =
        chainDist m 0 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS14, (5.10)], p. 27**: `A₁ = (1/σ_m)(1/(m − 2))/|x̲|^{m−2} −
(2/(m − 1))(1/σ_{m+1})(1/|x̲|^{m−2}) F̃_{m−2}(x₀/|x̲|)`,
`F̃_n(u) = ∫₀^u (1 + ζ²)^{−(n+1)/2} dζ`, `m ≥ 3`, `x̲ ≠ 0`. -/
theorem formula_5_10 {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ≠ 0) :
    chainKernelA 1 (x, t) =
      ((1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (1 / ((m : ℝ) - 2)) /
          ‖x‖ ^ (m - 2) -
        2 / ((m : ℝ) - 1) * (1 / sphereAreaHS m) / ‖x‖ ^ (m - 2) * upPotFt (m - 2) (t / ‖x‖) :
          ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §5.2], p. 27**: `F̃_n(u) = F_n(+∞) − F_n(1/u)`, `u > 0`, and
`A₁ = (2/(m − 1))(1/σ_{m+1})|x̲|^{2−m}F_{m−2}(|x̲|/x₀)`, `m ≥ 3`, `x̲ ≠ 0`. -/
theorem section_5_2_A_one {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    (∀ n : ℕ, 1 ≤ n → ∀ u : ℝ, 0 < u → upPotFt n u = upPotFInf n - upPotF n (1 / u)) ∧
      chainKernelA 1 (x, t) = ((2 / sphereAreaHS m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) *
        upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §5.2], p. 27**, corrected: `A₁(x₀, 0) = (2/σ_{m+1})/((m − 1)(m − 2))x₀^{2−m}`,
`m ≥ 3`; the printed value lacks the factor `1/σ_{m+1}` (`section_5_2_A_one_zero_printed`). -/
theorem section_5_2_A_one_zero {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) :
    chainKernelA 1 ((0 : EuclideanSpace ℝ (Fin m)), t) =
      ((2 / sphereAreaHS m / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (t ^ (m - 2))⁻¹ : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §5.2], p. 28**: `B₁ = (2/σ_{m+1})x₀(x̲/|x̲|^m)F_m(|x̲|/x₀) −
(2/(m − 1))(1/σ_{m+1})x̲/|x|^{m−1}`, in each coordinate, `m ≥ 3`, `x̲ ≠ 0`. -/
theorem section_5_2_B_one {m : ℕ} (hm : 3 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelB 1 j (x, t) = ((2 / sphereAreaHS m * t * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) -
      2 / sphereAreaHS m / ((m : ℝ) - 1) * x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) :
        ℂ) := sorry

/-- **[BDeBDeS14, §5.3], pp. 28–29**: `A₂ = a₀ ∗ A₁ = b₀ ∗ B₁`, `B₂ = a₀ ∗ B₁ = b₀ ∗ A₁`,
`C₂ = ½A₂ + ½ē₀B₂` is monogenic and `D̄C₂ = ∂_{x₀}C₂ = (−ē₀∂)C₂ = C₁`, at every `x₀ > 0`,
`m ≥ 4`. -/
theorem section_5_3 {m : ℕ} (hm : 4 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 1 q.2 ChainCoeff.a) (chainDist m 2 q.2 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 1 q.2 ChainCoeff.b) (chainDist m 2 q.2 ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 1 q.2 ChainCoeff.b) (chainDist m 2 q.2 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 1 q.2 ChainCoeff.a) (chainDist m 2 q.2 ChainCoeff.b))) ∧
    IsMonogenicHS (chainKernel m 2 ChainCoeff.c) {q | 0 < q.2} ∧
    (cauchyRiemannConjHS (chainKernel m 2 ChainCoeff.c) q = chainKernel m 1 ChainCoeff.c q ∧
      fderiv ℝ (chainKernel m 2 ChainCoeff.c) q (0, 1) = chainKernel m 1 ChainCoeff.c q ∧
      cliffordLift m (conjGenZeroOp m) (-spatialDiracHS (chainKernel m 2 ChainCoeff.c) q) =
        chainKernel m 1 ChainCoeff.c q) := sorry

/-- **[BDeBDeS14, §5.3], p. 28**: `A₂ = (2/(m − 1))(1/σ_{m+1}) x₀|x̲|^{2−m}F_{m−2}(|x̲|/x₀) −
(2/((m − 1)(m − 3)))(1/σ_{m+1})|x|^{3−m}` and `B₂ = (1/σ_{m+1}) x̲|x|²/|x̲|^m F_m(|x̲|/x₀) −
((m − 3)/(m − 1))(1/σ_{m+1}) x̲/|x̲|^{m−2} F_{m−2}(|x̲|/x₀)`, in each coordinate, `m ≥ 4`,
`x̲ ≠ 0`. -/
theorem section_5_3_explicit {m : ℕ} (hm : 4 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelA 2 (x, t) = ((2 / sphereAreaHS m / ((m : ℝ) - 1) * t / ‖x‖ ^ (m - 2) *
        upPotF (m - 2) (‖x‖ / t) - 2 / sphereAreaHS m / (((m : ℝ) - 1) * ((m : ℝ) - 3)) *
          (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) : ℝ) : ℂ) ∧
      chainKernelB 2 j (x, t) = ((2 / sphereAreaHS m / 2 * x j * (t ^ 2 + ‖x‖ ^ 2) / ‖x‖ ^ m *
        upPotF m (‖x‖ / t) - ((m : ℝ) - 3) / ((m : ℝ) - 1) * (2 / sphereAreaHS m / 2) * x j /
          ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, §5.3], p. 29**: `a₂ = a₀ ∗ a₁ = b₀ ∗ b₁`, `b₂ = a₀ ∗ b₁ = b₀ ∗ a₁`, `m ≥ 4`. -/
theorem section_5_3_boundary_values {m : ℕ} (hm : 4 ≤ m) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 1 0 ChainCoeff.a) (chainDist m 2 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 1 0 ChainCoeff.b) (chainDist m 2 0 ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.a)
        (chainDist m 1 0 ChainCoeff.b) (chainDist m 2 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
        (chainDist m 1 0 ChainCoeff.a) (chainDist m 2 0 ChainCoeff.b)) := sorry

/-- **[BDeBDeS14, Lemma 5.6], p. 29**, corrected: (i) `−∂a₂ = b₁`, `−∂b₂ = a₁`, `−ē₀∂c₂ = c₁`;
(ii) `H[a₂] = b₂`, `H[b₂] = a₂`, `ē₀H[c₂] = c₂`; (iii) `c_{−1} ∗ a₂ = c_{−1} ∗ ē₀b₂ = c_{−1} ∗ c₂ =
c₂`, the printed `c_{−1} ∗ b₂ = c₂` failing (`lemma_5_6_iii_printed`); (iv)
`c₀ ∗ a₁ = a₁ ∗ c₀ = c₂`, `c₀ ∗ ē₀b₁ = ē₀b₁ ∗ c₀ = c₂`, `m ≥ 4`. -/
theorem lemma_5_6 {m : ℕ} (hm : 4 ≤ m) :
    ((fun ℓ => -chainDiracDist (chainDist m 2 0 ChainCoeff.a) ℓ) = chainDist m 1 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m 2 0 ChainCoeff.b) ℓ) = chainDist m 1 0 ChainCoeff.a ∧
      cliffordMulLeftDist (conjGenZero m)
          (fun ℓ => -chainDiracDist (chainDist m 2 0 ChainCoeff.c) ℓ) =
        chainDist m 1 0 ChainCoeff.c) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 2 0 ChainCoeff.a) (chainDist m 2 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 2 0 ChainCoeff.b) (chainDist m 2 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.e0b)
        (chainDist m 2 0 ChainCoeff.c) (chainDist m 2 0 ChainCoeff.c)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 2 0 ChainCoeff.a) (chainDist m 2 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 2 0 ChainCoeff.e0b) (chainDist m 2 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
        (chainDist m 2 0 ChainCoeff.c) (chainDist m 2 0 ChainCoeff.c)) ∧
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.a)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 2 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m 1 0 ChainCoeff.a) (chainDist m 2 0 ChainCoeff.c)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.e0b)
        (chainDist m 0 0 ChainCoeff.c) (chainDist m 2 0 ChainCoeff.c) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
        (chainDist m 1 0 ChainCoeff.e0b) (chainDist m 2 0 ChainCoeff.c))) := sorry

/-- **[BDeBDeS14, Lemma 5.7], p. 30**: (i) `A₂ = a₁ ∗ A₀ = b₁ ∗ B₀ = a₂ ∗ A_{−1} = b₂ ∗ B_{−1}`,
(ii) `B₂ = a₁ ∗ B₀ = b₁ ∗ A₀ = a₂ ∗ B_{−1} = b₂ ∗ A_{−1}`, at every `x₀ > 0`, `m ≥ 4`. -/
theorem lemma_5_7 {m : ℕ} (hm : 4 ≤ m) {t : ℝ} (ht : 0 < t) :
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.a)
        (chainDist m 0 t ChainCoeff.a) (chainDist m 2 t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.b)
        (chainDist m 0 t ChainCoeff.b) (chainDist m 2 t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.a)
        (chainDist m 0 t ChainCoeff.b) (chainDist m 2 t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 1 0 ChainCoeff.b)
        (chainDist m 0 t ChainCoeff.a) (chainDist m 2 t ChainCoeff.b))) ∧
    ((IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 2 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m 2 t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 2 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m 2 t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 2 0 ChainCoeff.a)
        (chainDist m (-1) t ChainCoeff.b) (chainDist m 2 t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 2 0 ChainCoeff.b)
        (chainDist m (-1) t ChainCoeff.a) (chainDist m 2 t ChainCoeff.b))) := sorry

/-- **[BDeBDeS14, §5.4], pp. 30–31**: for `k = 1, 2, …` and `j + l + 1 = k`, `A_k = a_j ∗ A_l =
b_j ∗ B_l`, `B_k = a_j ∗ B_l = b_j ∗ A_l`, at every `x₀ ≥ 0` (at `x₀ = 0`, the boundary values
`a_k = a_j ∗ a_l = b_j ∗ b_l`, `b_k = a_j ∗ b_l = b_j ∗ a_l`), `m` large enough: `k + 1 < m`. -/
theorem section_5_4_recurrence {m : ℕ} (hm : 0 < m) {j l k : ℤ} (hj : 0 ≤ j) (hl : 0 ≤ l)
    (hjl : j + l + 1 = k) (hk : k + 1 < m) {t : ℝ} (ht : 0 ≤ t) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j 0 ChainCoeff.a)
        (chainDist m l t ChainCoeff.a) (chainDist m k t ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j 0 ChainCoeff.b)
        (chainDist m l t ChainCoeff.b) (chainDist m k t ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j 0 ChainCoeff.a)
        (chainDist m l t ChainCoeff.b) (chainDist m k t ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m j 0 ChainCoeff.b)
        (chainDist m l t ChainCoeff.a) (chainDist m k t ChainCoeff.b)) := sorry

/-- **[BDeBDeS14, §5.4], p. 31**: for `k = 1, 2, …`, (i) `∂_{x₀}A_k = A_{k−1}`, `−∂A_k = B_{k−1}`,
`D̄A_k = C_{k−1}`; (ii) `∂_{x₀}B_k = B_{k−1}`, `−∂B_k = A_{k−1}`, `D̄(ē₀B_k) = C_{k−1}`;
(iii) `DC_k = 0`; (iv) `D̄C_k = C_{k−1}`, `k + 1 < m`. -/
theorem section_5_4_potentials {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k + 1 < m)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    ((fderiv ℝ (chainKernel m k ChainCoeff.a) q (0, 1) = chainKernel m (k - 1) ChainCoeff.a q ∧
      -spatialDiracHS (chainKernel m k ChainCoeff.b) q = chainKernel m (k - 1) ChainCoeff.a q) ∧
    (fderiv ℝ (chainKernel m k ChainCoeff.b) q (0, 1) = chainKernel m (k - 1) ChainCoeff.b q ∧
      -spatialDiracHS (chainKernel m k ChainCoeff.a) q = chainKernel m (k - 1) ChainCoeff.b q)) ∧
    (cauchyRiemannConjHS (chainKernel m k ChainCoeff.a) q = chainKernel m (k - 1) ChainCoeff.c q ∧
      cauchyRiemannConjHS (chainKernel m k ChainCoeff.e0b) q =
        chainKernel m (k - 1) ChainCoeff.c q) ∧
    cauchyRiemannHS (chainKernel m k ChainCoeff.c) q = 0 ∧
    cauchyRiemannConjHS (chainKernel m k ChainCoeff.c) q = chainKernel m (k - 1) ChainCoeff.c q := sorry

/-- **[BDeBDeS14, Lemma 5.8], p. 32**: for `k = 1, 2, …` (and `k = 0`), (i) `−∂a_k = b_{k−1}`, (ii)
`−∂b_k = a_{k−1}`, (iii) `H[a_k] = b_{−1} ∗ a_k = b_k`, (iv) `H[b_k] = b_{−1} ∗ b_k = a_k`,
`k + 1 < m`. -/
theorem lemma_5_8 {m : ℕ} (hm : 0 < m) (k : ℕ) (hkm : (k : ℤ) + 1 < m) :
    ((fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.a) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.b) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.a) (chainDist m k 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.b) (chainDist m k 0 ChainCoeff.a)) := sorry

/-! ### Errata -/

/-- **[BDeBDeS14, §1 (v)], p. 3**, as printed: `H[Pv 1/x] = πδ`. It fails
(`introduction_v_hilbert`: `H[Pv 1/x] = −πδ`, `H² = −1` on the line). -/
theorem introduction_v_printed :
    ¬ IsTemperedConvolution ((1 / Real.pi : ℂ) • pvInvLine) pvInvLine
      ((Real.pi : ℂ) • TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))) := sorry

/-- **[BDeBDeS14, §1 (v)], p. 3**, as printed: `H[πY(−x)] = ln|x|`, read through `∂ₓ`
(`∂ₓ(πY(−x)) = −πδ`, `∂ₓ ln|x| = Pv 1/x`): `H[−πδ] = Pv 1/x`. It fails, `H[−πδ] = −Pv 1/x`; the
pair holds with `−ln|x|`. -/
theorem introduction_v_heaviside_printed :
    ¬ IsTemperedConvolution ((1 / Real.pi : ℂ) • pvInvLine)
      ((-(Real.pi : ℂ)) • TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))) pvInvLine := sorry

/-- **[BDeBDeS14, Proposition 4.1 (iii)], p. 13**, as printed: `b₀ ∗ C_{−2} = C_{−1}`. It fails
(`proposition_4_1_iii`: `ē₀b₀ ∗ C_{−2} = C_{−1}`): the coefficient `hc` has scalar part `0`. -/
theorem proposition_4_1_iii_printed {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    ¬ IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.b)
      (chainDist m (-2) t ChainCoeff.c) (chainDist m (-1) t ChainCoeff.c) := sorry

/-- **[BDeBDeS14, Proposition 4.1 (iv)], p. 13**, as printed: `c₀ ∗ B_{−2} = C_{−1}`. It fails
(`proposition_4_1_iv`: `c₀ ∗ ē₀B_{−2} = C_{−1}`). -/
theorem proposition_4_1_iv_printed {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    ¬ IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m 0 0 ChainCoeff.c)
      (chainDist m (-2) t ChainCoeff.b) (chainDist m (-1) t ChainCoeff.c) := sorry

/-- **[BDeBDeS14, Proposition 5.1 (i)], p. 23**, as printed, for `f = δ`: `D̄B₀ = C_{−1}`. It fails
(`proposition_5_1_i`: `D̄(ē₀B₀) = C_{−1}`). -/
theorem proposition_5_1_i_printed {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
      cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.b) q = chainKernel m (-1) ChainCoeff.c q := sorry

/-- **[BDeBDeS14, Proposition 5.1 (ii)], p. 23**, as printed, for `f = δ`: `c₀ = ē₀b₀`. It fails
(`proposition_5_1_ii`: `c₀ = a₀ ∗ c_{−1} = ē₀b₀ ∗ c_{−1}`). -/
theorem proposition_5_1_ii_printed {m : ℕ} (hm : 2 ≤ m) :
    chainDist m 0 0 ChainCoeff.c ≠ chainDist m 0 0 ChainCoeff.e0b := sorry

/-- **[BDeBDeS14, §5.2], p. 27**, as printed: `A₁(x₀, 0) = (2/((m − 1)(m − 2)))x₀^{2−m}`. It fails
already for `m = 3` (`section_5_2_A_one_zero`: the factor `1/σ_{m+1}` is missing). -/
theorem section_5_2_A_one_zero_printed : ¬ ∀ m : ℕ, 3 ≤ m → ∀ t : ℝ, 0 < t →
    chainKernelA (m := m) 1 ((0 : EuclideanSpace ℝ (Fin m)), t) =
      ((2 / (((m : ℝ) - 1) * ((m : ℝ) - 2)) * (t ^ (m - 2))⁻¹ : ℝ) : ℂ) := sorry

/-- **[BDeBDeS14, Lemma 5.6 (iii)], p. 29**, as printed: `c_{−1} ∗ b₂ = c₂`. It fails
(`lemma_5_6`: `c_{−1} ∗ ē₀b₂ = c₂`). -/
theorem lemma_5_6_iii_printed {m : ℕ} (hm : 4 ≤ m) :
    ¬ IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.c)
      (chainDist m 2 0 ChainCoeff.b) (chainDist m 2 0 ChainCoeff.c) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**, as printed: `Q̃_0(w) = 1`. With `Q_0(t, u²) = −1` (p. 18) the
homogenization `Q_0(t, u²) = u⁰Q̃_0(t/u)` forces `Q̃_0 = −1`, the value of the paper's Rodrigues and
Gegenbauer forms at `k = 0` (`section_4_3_Q_tilde_gegenbauer`). -/
theorem section_4_3_Q_tilde_zero_printed (m : ℕ) :
    ¬ ∀ u : ℝ, 0 < u → ∀ t : ℝ, (downPoly m (u ^ 2) (Polynomial.C (-1)) 0).eval t =
      u ^ 0 * (Polynomial.C (1 : ℝ)).eval (t / u) := sorry

/-- **[BDeBDeS14, §4.3], p. 19**, as printed: `B_{−k} = −(2^{2k+1}/σ_{m+1})
(Γ(−m − 2k + 2)/Γ(−m − k + 1)) (Γ(−m/2 + 1/2)/Γ(−m/2 + 3/2 − k)) (Γ(−m/2 + 1)/Γ(−m/2 − k + 2))
(x₀^{k−1}x̲/|x|^{m+2k−1}) ₂F₁(−(k + 1)/2, 1 − k/2; m/2; −|x̲|²/x₀²)`, the `Γ`-ratios read as limits.
It fails at `m = 2`, `k = 1` (`section_4_3_hypergeometric_B`: `2^{2k−1}`, `Γ(−m/2)/Γ(−m/2 − k + 1)`
and `₂F₁(−(k − 1)/2, 1 − k/2; m/2 + 1; ·)`). -/
theorem section_4_3_hypergeometric_B_printed :
    ¬ ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, 1 ≤ k → ∀ j : Fin m, ∃ ρ₁ ρ₂ ρ₃ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 1 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 + ε) /
        Real.Gamma (-(m : ℝ) / 2 - k + 2 + ε)) (𝓝[≠] 0) (𝓝 ρ₃) ∧
      ∀ {t : ℝ}, 0 < t → ∀ {x : EuclideanSpace ℝ (Fin m)}, x ≠ 0 →
        chainKernelB (-(k : ℤ)) j (x, t) =
          ((-(2 ^ (2 * k + 1) / sphereAreaHS m) * ρ₁ * ρ₂ * ρ₃ *
            (t ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
            ordinaryHypergeometric (-((k : ℝ) + 1) / 2) (1 - (k : ℝ) / 2) ((m : ℝ) / 2)
              (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := sorry

end CliffordAnalysis.Comparator.BDeBDeS14
