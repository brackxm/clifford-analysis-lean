/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.HarmonicPotentialOperators
public import CliffordAnalysis.Hardy.HarmonicPotentialLower
public import ClassicalAnalysis.PotentialTheory.HilbertDiracLogFundamental

/-!
# The comparator challenge: [BDeBDeS13]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2013BoundaryValuesConvolution.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Topology ClassicalAnalysis Set

open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace Laplacian LineDeriv

namespace CliffordAnalysis.Comparator.BDeBDeS13

/-! ### §2: Clifford analysis -/

/-- **[BDeBDeS13, (2.1)], p. 4**: `T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l))(−Δ)ˡδ`, as convolution
kernels. -/
theorem formula_2_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (-(Module.finrank ℝ V : ℂ) - 2 * l)) f y =
      ((Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l) * Real.Gamma (Module.finrank ℝ V / 2 + l)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] f) y) := sorry

/-- **[BDeBDeS13, (2.2)], p. 4**: `U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1))∂^{2l+1}δ`, as
convolution kernels, in the direction `v`. -/
theorem formula_2_2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (-(Module.finrank ℝ V : ℂ) - 2 * l - 1)) f y =
      -(((Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (Module.finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} f)) y)) := sorry

/-- **[BDeBDeS13, Proposition 2.1 (i)], p. 4**: `T*_α ∗ T*_β = π^{m/2}Γ(−(α + β + m)/2)/
(Γ(−α/2)Γ(−β/2)) T*_{α+β+m}`, genuine for `(α, β) ∈ Ω`. -/
theorem proposition_2_1_i {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {α β : ℂ} (h : (α, β) ∈ convOmegaSet (Module.finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + Module.finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β)
      (convConst V α β • tStar V (α + β + Module.finrank ℝ V)) := sorry

/-- **[BDeBDeS13, Proposition 2.1 (ii)], p. 4**: `U*_α ∗ T*_β = T*_β ∗ U*_α =
π^{m/2}Γ(−(α + β + m − 1)/2)/(Γ(−(α − 1)/2)Γ(−β/2)) U*_{α+β+m}`, in the direction `v`. -/
theorem proposition_2_1_ii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (v : V) {α β : ℂ} (h : (α + 1, β) ∈ convOmegaSet (Module.finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + Module.finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedConvolution (uStar V v α) (tStar V β)
        (convConst V (α - 1) β • uStar V v (α + β + Module.finrank ℝ V)) ∧
      IsTemperedConvolution (tStar V β) (uStar V v α)
        (convConst V (α - 1) β • uStar V v (α + β + Module.finrank ℝ V)) := sorry

/-- **[BDeBDeS13, Proposition 2.1 (iii)], p. 4**: `U*_α ∗ U*_β = U*_β ∗ U*_α =
π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)Γ((1 − β)/2)) T*_{α+β+m}`, the scalar part
`−∑ᵢ U*_{α,i} ∗ U*_{β,i}`. -/
theorem proposition_2_1_iii {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (α + 1, β + 1) ∈ convOmegaSet (Module.finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + Module.finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      ((-convConstUU V α β) • tStar V (α + β + Module.finrank ℝ V)) := sorry

/-! ### §3: the harmonic and monogenic potentials -/

/-- **[BDeBDeS13, §3], pp. 5–6**: the downstream boundary values `a_{−2ℓ} = (−∂)^{2ℓ−1}H`,
`b_{−2ℓ} = (−∂)^{2ℓ−1}δ`, `a_{−2ℓ−1} = ∂^{2ℓ}δ`, `b_{−2ℓ−1} = ∂^{2ℓ}H`, `ℓ = 1, 2, …`. -/
theorem section_3_downstream {m : ℕ} (hm : 0 < m) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.a =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ - 1] (chainDist m (-1) 0 ChainCoeff.b) ∧
      chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.b =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ - 1] (chainDist m (-1) 0 ChainCoeff.a)) ∧
    (chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.a =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ] (chainDist m (-1) 0 ChainCoeff.a) ∧
      chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.b =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ] (chainDist m (-1) 0 ChainCoeff.b)) := sorry

/-- **[BDeBDeS13, §3], p. 6**: the downstream boundary values in their `T*`, `U*` forms, for
`ℓ = n + 1`: `a_{−2ℓ} = −2^{2ℓ−1}Γ((m + 2ℓ − 1)/2)/π^{(m−2ℓ+1)/2} T*_{−m−2ℓ+1}`,
`b_{−2ℓ} = 2^{2ℓ−1}Γ((m + 2ℓ)/2)/π^{(m−2ℓ+2)/2} U*_{−m−2ℓ+1}`, and for `ℓ = n`,
`a_{−2ℓ−1} = 2^{2ℓ}Γ((m + 2ℓ)/2)/π^{(m−2ℓ)/2} T*_{−m−2ℓ}`,
`b_{−2ℓ−1} = −2^{2ℓ}Γ((m + 2ℓ + 1)/2)/π^{(m−2ℓ+1)/2} U*_{−m−2ℓ}`, in each coordinate. -/
theorem section_3_downstream_values {m : ℕ} (hm : 0 < m) (n : ℕ) (j : Fin m) :
    chainDistA (m := m) (-2 * n - 2) 0 = ((-(2 ^ (2 * n + 1) *
      Real.Gamma (((m : ℝ) + 2 * n + 1) / 2) / Real.pi ^ (((m : ℝ) - 2 * n - 1) / 2)) : ℝ) : ℂ) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 2 * n - 1) ∧
    chainDistB (m := m) (-2 * n - 2) 0 j = ((2 ^ (2 * n + 1) *
      Real.Gamma (((m : ℝ) + 2 * n + 2) / 2) / Real.pi ^ (((m : ℝ) - 2 * n) / 2) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * n - 1) ∧
    chainDistA (m := m) (-2 * n - 1) 0 = ((2 ^ (2 * n) * Real.Gamma (((m : ℝ) + 2 * n) / 2) /
      Real.pi ^ (((m : ℝ) - 2 * n) / 2) : ℝ) : ℂ) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 2 * n) ∧
    chainDistB (m := m) (-2 * n - 1) 0 j = ((-(2 ^ (2 * n) *
      Real.Gamma (((m : ℝ) + 2 * n + 1) / 2) / Real.pi ^ (((m : ℝ) - 2 * n + 1) / 2)) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * n) := sorry

/-- **[BDeBDeS13, Lemma 3.1 (i)], p. 6**: for `k = 1, 2, …`,
`a_{−k} →(−∂) b_{−k−1} →(−∂) a_{−k−2}`. -/
theorem lemma_3_1_i {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) :
    (fun ℓ => -chainDiracDist (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) ℓ) =
        chainDist m (-(k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m (-(k : ℤ) - 1) 0 ChainCoeff.b) ℓ) =
        chainDist m (-(k : ℤ) - 2) 0 ChainCoeff.a := sorry

/-- **[BDeBDeS13, Lemma 3.1 (ii)], p. 6**: `H[a_{−k}] = b_{−k}`, `H[b_{−k}] = a_{−k}`. -/
theorem lemma_3_1_ii {m : ℕ} (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS13, Lemma 3.1 (iii)], p. 6**: `a_{−j} ∗ a_{−k} = a_{−j−k+1}`,
`a_{−j} ∗ b_{−k} = b_{−j} ∗ a_{−k} = b_{−j−k+1}`, `b_{−j} ∗ b_{−k} = a_{−j−k+1}`. -/
theorem lemma_3_1_iii {m : ℕ} (hm : 0 < m) (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.a)) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.a)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.b) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-(j : ℤ)) 0 ChainCoeff.b)
        (chainDist m (-(k : ℤ)) 0 ChainCoeff.a) (chainDist m (-(j : ℤ) - k + 1) 0 ChainCoeff.b)) := sorry

/-- **[BDeBDeS13, (3.1)], p. 7**: `B₀ = (2/σ_{m+1})(x̲/|x̲|^m)F_m(|x̲|/x₀)`, in each coordinate,
`F_m(v) = ∫₀^v η^{m−1}(1 + η²)^{−(m+1)/2} dη`, `m ≥ 2`, `x̲ ≠ 0`. -/
theorem formula_3_1 {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelB 0 j (x, t) =
      ((2 / sphereAreaHS m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ) := sorry

/-- **[BDeBDeS13, Lemma 3.2], p. 7**: (i) `−∂a₀ = b_{−1} = H`, `−∂b₀ = a_{−1} = δ`;
(ii) `H[a₀] = b₀`, `H[b₀] = a₀`, `m ≥ 2`. -/
theorem lemma_3_2 {m : ℕ} (hm : 2 ≤ m) :
    ((fun ℓ => -chainDiracDist (chainDist m 0 0 ChainCoeff.a) ℓ) = chainDist m (-1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m 0 0 ChainCoeff.b) ℓ) =
        chainDist m (-1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 0 ChainCoeff.a) (chainDist m 0 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 0 ChainCoeff.b) (chainDist m 0 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS13, Remark 3.1], pp. 7–8**: `C₀ = ½A₀ + ½ē₀B₀` is a monogenic potential of the
Cauchy kernel in `ℝ₊^{m+1}`: `D̄C₀ = C_{−1}` and `DC₀ = 0`, `m ≥ 2`. -/
theorem remark_3_1 {m : ℕ} (hm : 2 ≤ m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.c) q = chainKernel m (-1) ChainCoeff.c q ∧
      cauchyRiemannHS (chainKernel m 0 ChainCoeff.c) q = 0 := sorry

/-- **[BDeBDeS13, Lemma 3.3], p. 8**: (i) `−∂a₁ = b₀`, `−∂b₁ = a₀`; (ii) `H[a₁] = b₁`,
`H[b₁] = a₁`, `m ≥ 3`. -/
theorem lemma_3_3 {m : ℕ} (hm : 3 ≤ m) :
    ((fun ℓ => -chainDiracDist (chainDist m 1 0 ChainCoeff.a) ℓ) = chainDist m 0 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m 1 0 ChainCoeff.b) ℓ) = chainDist m 0 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 0 ChainCoeff.a) (chainDist m 1 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 1 0 ChainCoeff.b) (chainDist m 1 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS13, Lemma 3.4], p. 9**: (i) `−∂a₂ = b₁`, `−∂b₂ = a₁`; (ii) `H[a₂] = b₂`,
`H[b₂] = a₂`, `m ≥ 4`. -/
theorem lemma_3_4 {m : ℕ} (hm : 4 ≤ m) :
    ((fun ℓ => -chainDiracDist (chainDist m 2 0 ChainCoeff.a) ℓ) = chainDist m 1 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m 2 0 ChainCoeff.b) ℓ) = chainDist m 1 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 2 0 ChainCoeff.a) (chainDist m 2 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 2 0 ChainCoeff.b) (chainDist m 2 0 ChainCoeff.a)) := sorry

/-- **[BDeBDeS13, §3], pp. 9–10**: the upstream boundary values in their `T*`, `U*` forms:
`a_{2k} = −2^{−2k−1}Γ((m − 2k − 1)/2)/π^{(m+2k+1)/2} T*_{−m+2k+1}`,
`a_{2k−1} = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2} T*_{−m+2k}`,
`b_{2k} = 2^{−2k−1}Γ((m − 2k)/2)/π^{(m+2k+2)/2} U*_{−m+2k+1}`,
`b_{2k−1} = −2^{−2k}Γ((m − 2k + 1)/2)/π^{(m+2k+1)/2} U*_{−m+2k}`, in each coordinate,
`2k + 1 < m`. -/
theorem section_3_upstream_values {m : ℕ} (k : ℕ) (hk : 2 * k + 1 < m) (j : Fin m) :
    chainDistA (m := m) (2 * k) 0 = ((-(1 / 2 ^ (2 * k + 1) *
      Real.Gamma (((m : ℝ) - 2 * k - 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k + 1) ∧
    chainDistA (m := m) (2 * k - 1) 0 = ((1 / 2 ^ (2 * k) * Real.Gamma (((m : ℝ) - 2 * k) / 2) /
      Real.pi ^ (((m : ℝ) + 2 * k) / 2) : ℝ) : ℂ) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k) ∧
    chainDistB (m := m) (2 * k) 0 j = ((1 / 2 ^ (2 * k + 1) *
      Real.Gamma (((m : ℝ) - 2 * k) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 2) / 2) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k + 1) ∧
    chainDistB (m := m) (2 * k - 1) 0 j = ((-(1 / 2 ^ (2 * k) *
      Real.Gamma (((m : ℝ) - 2 * k + 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
        uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k) := sorry

/-- **[BDeBDeS13, Lemma 3.5], p. 10**: for `k = 1, 2, …`, (i) `−∂a_k = b_{k−1}`,
`−∂b_k = a_{k−1}`; (ii) `H[a_k] = b_{−1} ∗ a_k = b_k`, `H[b_k] = b_{−1} ∗ b_k = a_k`,
`k + 1 < m`. -/
theorem lemma_3_5 {m : ℕ} (hm : 0 < m) (k : ℕ) (hkm : (k : ℤ) + 1 < m) :
    ((fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.a) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.b) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.a) (chainDist m k 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.b) (chainDist m k 0 ChainCoeff.a)) := sorry

/-! ### §4: the powers of the Dirac operator -/

/-- **[BDeBDeS13, (4.1)], p. 10**: the kernel `∂^μδ = z⁺_μa_μT*_{−m−μ} − z⁻_μb_μU*_{−m−μ}`
(scalar part `diracPowScalar`, vector part `diracPowVector`) has the symbol
`(2π|ξ|)^μ(z⁺_μ + z⁻_μh)`, `h = (i/|ξ|)ξ̲`, for `Re μ > −m`. -/
theorem formula_4_1 {m : ℕ} (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    powKernel m μ (zPlus μ) (zMinus μ) ℓ = (ℓ 1 : ℂ) • diracPowScalar (EuclideanSpace ℝ (Fin m)) μ +
      ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ)) : ℂ) •
          diracPowVector (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) μ ∧
    IsFunctionDist (𝓕 (powKernel m μ (zPlus μ) (zMinus μ) ℓ)) fun ξ =>
      powSymbol μ ξ * chainCoeffEval ℓ (zPlus μ • ChainCoeff.a + zMinus μ • ChainCoeff.b) ξ := sorry

/-- **[BDeBDeS13, (4.2)], p. 10**: `∂^{2k}δ = 2^{2k}Γ((m + 2k)/2)/π^{(m−2k)/2} T*_{−m−2k} =
a_{2k}T*_{−m−2k}`, `k ∈ ℤ`. -/
theorem formula_4_2_even {m : ℕ} (k : ℤ) :
    powKernel m (2 * k) (zPlus (2 * k)) (zMinus (2 * k)) = fun ℓ => (ℓ 1 : ℂ) •
      (powConstA (EuclideanSpace ℝ (Fin m)) (2 * k) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 2 * k)) := sorry

/-- **[BDeBDeS13, (4.2)], p. 10**: `∂^{2k+1}δ = −2^{2k+1}Γ((m + 2k + 2)/2)/π^{(m−2k)/2}
U*_{−m−2k−1} = −b_{2k+1}U*_{−m−2k−1}`, `k ∈ ℤ`. -/
theorem formula_4_2_odd {m : ℕ} (k : ℤ) :
    powKernel m (2 * k + 1) (zPlus (2 * k + 1)) (zMinus (2 * k + 1)) = fun ℓ =>
      ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ)) : ℂ) • (-powConstB (EuclideanSpace ℝ (Fin m)) (2 * k + 1) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
            (-(m : ℂ) - (2 * k + 1))) := sorry

/-- **[BDeBDeS13, Proposition 4.1], p. 10**: `∂^μδ ∗ ∂^νδ = ∂^{μ+ν}δ`, genuine for
`Re μ, Re ν, Re(μ + ν) > −m`. -/
theorem proposition_4_1 {m : ℕ} (hm : 0 < m) {μ ν : ℂ} (hμ : -(m : ℝ) < μ.re)
    (hν : -(m : ℝ) < ν.re) (hμν : -(m : ℝ) < (μ + ν).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zPlus μ) (zMinus μ))
      (powKernel m ν (zPlus ν) (zMinus ν)) (powKernel m (μ + ν) (zPlus (μ + ν)) (zMinus (μ + ν))) := sorry

/-- **[BDeBDeS13, Corollary 4.1], p. 11**: `∂^μδ ∗ ∂^{−μ}δ = δ`, so `E_μ = ∂^{−μ}δ` is the
fundamental solution of `∂^μ`, genuine for `|Re μ| < m`. -/
theorem corollary_4_1 {m : ℕ} (hm : 0 < m) {μ : ℂ} (h₁ : -(m : ℝ) < μ.re) (h₂ : μ.re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zPlus μ) (zMinus μ))
      (powKernel m (-μ) (zPlus (-μ)) (zMinus (-μ))) (chainDist m (-1) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS13, §4], p. 11**: `E_{2k} = ∂^{−2k}δ = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2} T*_{−m+2k}`
and `E_{2k+1} = ∂^{−2k−1}δ = −2^{−2k−1}Γ((m − 2k)/2)/π^{(m+2k+2)/2} U*_{−m+2k+1}`, `k ∈ ℤ`, the
constants `a_{−2k}`, `b_{−2k−1}`. -/
theorem section_4_E {m : ℕ} (k : ℤ) :
    powKernel m (-(2 * k)) (zPlus (-(2 * k))) (zMinus (-(2 * k))) = (fun ℓ => (ℓ 1 : ℂ) •
      (powConstA (EuclideanSpace ℝ (Fin m)) (-(2 * k)) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k))) ∧
    powKernel m (-(2 * k + 1)) (zPlus (-(2 * k + 1))) (zMinus (-(2 * k + 1))) = fun ℓ =>
      ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ)) : ℂ) • (-powConstB (EuclideanSpace ℝ (Fin m)) (-(2 * k + 1)) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + (2 * k + 1))) := sorry

/-- **[BDeBDeS13, Proposition 4.2], p. 11**, cited from [BDKDE06]: for even `m = 2(j + 1)`,
`E_{m+2i} = (p_{2i} ln r + q_{2i})T*_{2i}` is the fundamental solution of
`∂^{m+2i} = (−Δ)^{m/2+i}`. -/
theorem proposition_4_2_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : Module.finrank ℝ V = 2 * (j + 1)) (i : ℕ) (φ : 𝓢(V, ℂ)) :
    pEven (Module.finrank ℝ V) i * (radialNormalizer V (2 * i) * ∫ x, (‖x‖ : ℂ) ^ (2 * i : ℂ) *
        Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ) x) +
      qEven (Module.finrank ℝ V) i * tStar V (2 * i) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ) =
        φ 0 := sorry

/-- **[BDeBDeS13, Proposition 4.2], p. 11**: for even `m`, `E_{m+2i+1} = (p_{2i+1} ln r +
q_{2i+1})U*_{2i+1}` is the fundamental solution of `∂^{m+2i+1}`, the scalar part of `∂E`. -/
theorem proposition_4_2_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : Module.finrank ℝ V = 2 * (j + 1)) (i : ℕ) (φ : 𝓢(V, ℂ)) :
    pOdd (Module.finrank ℝ V) i * (radialNormalizer V (2 * i + 1 + 1) * ∑ l, ∫ x,
        (‖x‖ : ℂ) ^ (2 * i + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, b l⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          (∂_{b l} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ)) x)) +
      qOdd (Module.finrank ℝ V) i * ∑ l, uStar V (b l) (2 * i + 1)
        (∂_{b l} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ)) = φ 0 := sorry

/-- **[BDeBDeS13, Proposition 4.2], p. 11**: the constants satisfy `p_{2j+2} = p_{2j+1}/(2j + 2)`,
`q_{2j+2} = (q_{2j+1} − p_{2j+1}/(2j + 2))/(2j + 2)`, `p_{2j+1} = −p_{2j}/(2π)`,
`q_{2j+1} = −(q_{2j} − p_{2j}/(m + 2j))/(2π)`, with `p₀ = −1/(2^{m−1}π^m)`, `q₀ = 0`. -/
theorem proposition_4_2_constants (m j : ℕ) :
    (pEven m (j + 1) = pOdd m j / (2 * (j + 1 : ℕ)) ∧
      qEven m (j + 1) = (qOdd m j - pOdd m j / (2 * (j + 1 : ℕ))) / (2 * (j + 1 : ℕ))) ∧
    (pOdd m j = -(1 / (2 * Real.pi)) * pEven m j ∧
      qOdd m j = -(1 / (2 * Real.pi)) * (qEven m j - pEven m j / ((m : ℂ) + 2 * j))) ∧
    (pEven m 0 = -1 / (2 ^ (m - 1) * (Real.pi : ℂ) ^ m) ∧ qEven m 0 = 0) := sorry

/-! ### §5: the operator `^μH` -/

/-- **[BDeBDeS13, §5], p. 13**: the kernel `∂^μH = z⁻_μa_μT*_{−m−μ} − z⁺_μb_μU*_{−m−μ}` has the
symbol `(2π|ξ|)^μ(z⁻_μ + z⁺_μh)` and is the convolution `∂^μH = ∂^μδ ∗ H`, genuine for
`Re μ > −m`. -/
theorem section_5_kernel {m : ℕ} (hm : 0 < m) {μ : ℂ} (hμ : -(m : ℝ) < μ.re) :
    (∀ ℓ, IsFunctionDist (𝓕 (powKernel m μ (zMinus μ) (zPlus μ) ℓ)) fun ξ =>
      powSymbol μ ξ * chainCoeffEval ℓ (zMinus μ • ChainCoeff.a + zPlus μ • ChainCoeff.b) ξ) ∧
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zPlus μ) (zMinus μ))
      (chainDist m (-1) 0 ChainCoeff.b) (powKernel m μ (zMinus μ) (zPlus μ)) := sorry

/-- **[BDeBDeS13, (5.1)], p. 13**: `∂^{2k}H = −2^{2k}Γ((m + 2k + 1)/2)/π^{(m−2k+1)/2}
U*_{−m−2k} = −b_{2k}U*_{−m−2k}`, `k ∈ ℤ`. -/
theorem formula_5_1_even {m : ℕ} (k : ℤ) :
    powKernel m (2 * k) (zMinus (2 * k)) (zPlus (2 * k)) = fun ℓ =>
      ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ)) : ℂ) • (-powConstB (EuclideanSpace ℝ (Fin m)) (2 * k) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * k)) := sorry

/-- **[BDeBDeS13, (5.1)], p. 13**: `∂^{2k+1}H = 2^{2k+1}Γ((m + 2k + 1)/2)/π^{(m−2k−1)/2}
T*_{−m−2k−1} = a_{2k+1}T*_{−m−2k−1}`, `k ∈ ℤ`; at `k = 0` the Hilbert–Dirac kernel
`^1H = (−Δ)^{1/2}`. -/
theorem formula_5_1_odd {m : ℕ} (k : ℤ) :
    powKernel m (2 * k + 1) (zMinus (2 * k + 1)) (zPlus (2 * k + 1)) = fun ℓ => (ℓ 1 : ℂ) •
      (powConstA (EuclideanSpace ℝ (Fin m)) (2 * k + 1) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - (2 * k + 1))) := sorry

/-- **[BDeBDeS13, Proposition 5.1], p. 13**, corrected: `∂^μH ∗ ∂^νH = ∂^{μ+ν}δ`, genuine for
`Re μ, Re ν, Re(μ + ν) > −m`; the printed `∂^{μ+ν}H` fails (`proposition_5_1_printed`). -/
theorem proposition_5_1 {m : ℕ} (hm : 0 < m) {μ ν : ℂ} (hμ : -(m : ℝ) < μ.re)
    (hν : -(m : ℝ) < ν.re) (hμν : -(m : ℝ) < (μ + ν).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zMinus μ) (zPlus μ))
      (powKernel m ν (zMinus ν) (zPlus ν)) (powKernel m (μ + ν) (zPlus (μ + ν)) (zMinus (μ + ν))) := sorry

/-- **[BDeBDeS13, Corollary 5.1], p. 13**: `∂^μH ∗ ∂^{−μ}H = δ`, so `F_μ = ∂^{−μ}H` is the
fundamental solution of `^μH`, genuine for `|Re μ| < m`. -/
theorem corollary_5_1 {m : ℕ} (hm : 0 < m) {μ : ℂ} (h₁ : -(m : ℝ) < μ.re) (h₂ : μ.re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zMinus μ) (zPlus μ))
      (powKernel m (-μ) (zMinus (-μ)) (zPlus (-μ))) (chainDist m (-1) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS13, §5], pp. 13–14**: `F_{2k} = ∂^{−2k}H = −2^{−2k}Γ((m − 2k + 1)/2)/π^{(m+2k+1)/2}
U*_{−m+2k}` and `F_{2k+1} = ∂^{−2k−1}H = 2^{−2k−1}Γ((m − 2k − 1)/2)/π^{(m+2k+1)/2}
T*_{−m+2k+1}`, `k ∈ ℤ`, the constants `b_{−2k}`, `a_{−2k−1}`. -/
theorem section_5_F {m : ℕ} (k : ℤ) :
    powKernel m (-(2 * k)) (zMinus (-(2 * k))) (zPlus (-(2 * k))) = (fun ℓ =>
      ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ)) : ℂ) • (-powConstB (EuclideanSpace ℝ (Fin m)) (-(2 * k)) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k))) ∧
    powKernel m (-(2 * k + 1)) (zMinus (-(2 * k + 1))) (zPlus (-(2 * k + 1))) = fun ℓ =>
      (ℓ 1 : ℂ) • (powConstA (EuclideanSpace ℝ (Fin m)) (-(2 * k + 1)) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + (2 * k + 1))) := sorry

/-- **[BDeBDeS13, Proposition 5.2], p. 14**: `H[E_μ] = H ∗ ∂^{−μ}δ = ∂^{−μ}H = F_μ`, genuine for
`Re μ < m`. -/
theorem proposition_5_2 {m : ℕ} (hm : 0 < m) {μ : ℂ} (hμ : μ.re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
      (powKernel m (-μ) (zPlus (-μ)) (zMinus (-μ))) (powKernel m (-μ) (zMinus (-μ)) (zPlus (-μ))) := sorry

/-- **[BDeBDeS13, Proposition 5.3], p. 14**: for odd `m = 2r + 1`, `F_{m+2j} = (p_{2j} ln r +
q_{2j})T*_{2j}` is the fundamental solution of `^{m+2j}H = ∂^{m+2j}H∗`: `^{m+2j}H ∗ F =
∑ᵢ 𝓗ᵢ ∗ Eᵢ = δ` with `Eᵢ = −∂ᵢ(−Δ)^{r+j}F`, a genuine convolution, the constants of
Proposition 4.2. -/
theorem proposition_5_3_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {r : ℕ}
    (hm : Module.finrank ℝ V = 2 * r + 1) (j : ℕ) (E : ι → 𝓢'(V, ℂ))
    (hE : ∀ i (φ : 𝓢(V, ℂ)), E i φ = pEven (Module.finrank ℝ V) j * (radialNormalizer V (2 * j) *
        ∫ x, (‖x‖ : ℂ) ^ (2 * j : ℂ) * Complex.log ‖x‖ *
          (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ)) x) +
      qEven (Module.finrank ℝ V) j * tStar V (2 * j)
        (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ))) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) E
      (TemperedDistribution.delta (0 : V)) := sorry

/-- **[BDeBDeS13, Proposition 5.3], p. 14**: for odd `m = 2r + 1`, `F_{m+2j+1} = (p_{2j+1} ln r +
q_{2j+1})U*_{2j+1}` is the fundamental solution of `^{m+2j+1}H`, the scalar part
`−∑ᵢ 𝓗ᵢ ∗ (−Δ)^{r+j+1}Fᵢ = δ` (`Eᵢ = −(−Δ)^{r+j+1}Fᵢ`), a genuine convolution. -/
theorem proposition_5_3_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {r : ℕ}
    (hm : Module.finrank ℝ V = 2 * r + 1) (j : ℕ) (E : ι → 𝓢'(V, ℂ))
    (hE : ∀ i (φ : 𝓢(V, ℂ)), E i φ = -(pOdd (Module.finrank ℝ V) j *
      (radialNormalizer V (2 * j + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * j + 1 : ℂ) * Complex.log ‖x‖ *
        (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ) x)) +
      qOdd (Module.finrank ℝ V) j * uStar V (b i) (2 * j + 1)
        ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ))) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) E
      (TemperedDistribution.delta (0 : V)) := sorry

/-- **[BDeBDeS13, §§5, 6], pp. 12, 15**: the boundary values are fundamental solutions of the powers
of `∂` and of `^μH`: `a_{2k−1} = E_{2k} = ∂^{−2k}δ` and `b_{2k−1} = F_{2k} = ∂^{−2k}H` for
`2k < m`, `b_{2k} = −E_{2k+1} = −∂^{−2k−1}δ` and `a_{2k} = −F_{2k+1} = −∂^{−2k−1}H` for
`2k + 1 < m`, `k ∈ ℤ`. -/
theorem section_5_boundary_values {m : ℕ} (hm : 0 < m) (k : ℤ) :
    (2 * k < m → chainDist m (2 * k - 1) 0 ChainCoeff.a =
        powKernel m (-(2 * k)) (zPlus (-(2 * k))) (zMinus (-(2 * k)))) ∧
    (2 * k < m → chainDist m (2 * k - 1) 0 ChainCoeff.b =
        powKernel m (-(2 * k)) (zMinus (-(2 * k))) (zPlus (-(2 * k)))) ∧
    (2 * k + 1 < m → chainDist m (2 * k) 0 ChainCoeff.b = fun ℓ =>
        -powKernel m (-(2 * k + 1)) (zPlus (-(2 * k + 1))) (zMinus (-(2 * k + 1))) ℓ) ∧
    (2 * k + 1 < m → chainDist m (2 * k) 0 ChainCoeff.a = fun ℓ =>
        -powKernel m (-(2 * k + 1)) (zMinus (-(2 * k + 1))) (zPlus (-(2 * k + 1))) ℓ) := sorry

/-! ### §6: the powers of the Laplace operator -/

/-- **[BDeBDeS13, §6], p. 15**: the kernel `(−Δ)^βδ = 2^{2β}Γ((m + 2β)/2)/π^{(m−2β)/2}
T*_{−m−2β} = a_{2β}T*_{−m−2β}` has the symbol `(2π|ξ|)^{2β}`, `Re 2β > −m`. -/
theorem section_6_kernel {m : ℕ} (hm : 0 < m) {β : ℂ} (hβ : -(m : ℝ) < (2 * β).re)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    powKernel m (2 * β) 1 0 ℓ = (ℓ 1 : ℂ) • (powConstA (EuclideanSpace ℝ (Fin m)) (2 * β) •
      tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 2 * β)) ∧
    IsFunctionDist (𝓕 (powKernel m (2 * β) 1 0 ℓ)) fun ξ =>
      powSymbol (2 * β) ξ * chainCoeffEval ℓ ((1 : ℂ) • ChainCoeff.a + (0 : ℂ) • ChainCoeff.b) ξ := sorry

/-- **[BDeBDeS13, (6.1)], p. 16**: `(−Δ)ᵏδ = 2^{2k}Γ((m + 2k)/2)/π^{(m−2k)/2} T*_{−m−2k} = ∂^{2k}δ`,
`k ∈ ℤ`. -/
theorem formula_6_1 {m : ℕ} (k : ℤ) :
    powKernel m (2 * k) 1 0 = powKernel m (2 * k) (zPlus (2 * k)) (zMinus (2 * k)) := sorry

/-- **[BDeBDeS13, (6.2)], p. 16**: `(−Δ)^{k+1/2}δ = 2^{2k+1}Γ((m + 2k + 1)/2)/π^{(m−2k−1)/2}
T*_{−m−2k−1} = ∂^{2k+1}H`, `k ∈ ℤ`. -/
theorem formula_6_2 {m : ℕ} (k : ℤ) :
    powKernel m (2 * k + 1) 1 0 =
      powKernel m (2 * k + 1) (zMinus (2 * k + 1)) (zPlus (2 * k + 1)) := sorry

/-- **[BDeBDeS13, Proposition 6.1], p. 16**: `(−Δ)^αδ ∗ (−Δ)^βδ = (−Δ)^{α+β}δ`, genuine for
`Re 2α, Re 2β, Re 2(α + β) > −m`. -/
theorem proposition_6_1 {m : ℕ} (hm : 0 < m) {α β : ℂ} (hα : -(m : ℝ) < (2 * α).re)
    (hβ : -(m : ℝ) < (2 * β).re) (hαβ : -(m : ℝ) < (2 * (α + β)).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * α) 1 0)
      (powKernel m (2 * β) 1 0) (powKernel m (2 * (α + β)) 1 0) := sorry

/-- **[BDeBDeS13, Corollary 6.1], p. 16**: `(−Δ)^βδ ∗ (−Δ)^{−β}δ = δ`, so `K_β = (−Δ)^{−β}δ` is
the fundamental solution of `(−Δ)^β`, genuine for `|Re 2β| < m`. -/
theorem corollary_6_1 {m : ℕ} (hm : 0 < m) {β : ℂ} (h₁ : -(m : ℝ) < (2 * β).re)
    (h₂ : (2 * β).re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 1 0)
      (powKernel m (2 * -β) 1 0) (chainDist m (-1) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS13, (6.3)], p. 16**: `K_k = (−Δ)^{−k}δ = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2}
T*_{−m+2k}` and `K_{k+1/2} = (−Δ)^{−k−1/2}δ = 2^{−2k−1}Γ((m − 2k − 1)/2)/π^{(m+2k+1)/2}
T*_{−m+2k+1}`, `k ∈ ℤ`, the constants `a_{−2k}`, `a_{−2k−1}`. -/
theorem formula_6_3 {m : ℕ} (k : ℤ) :
    powKernel m (-(2 * k)) 1 0 = (fun ℓ => (ℓ 1 : ℂ) •
      (powConstA (EuclideanSpace ℝ (Fin m)) (-(2 * k)) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k))) ∧
    powKernel m (-(2 * k + 1)) 1 0 = fun ℓ => (ℓ 1 : ℂ) •
      (powConstA (EuclideanSpace ℝ (Fin m)) (-(2 * k + 1)) •
        tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + (2 * k + 1))) := sorry

/-- **[BDeBDeS13, §7], p. 17**: the boundary values `a_k` are fundamental solutions of the powers
of `−Δ`: `a_{2k} = −K_{k+1/2} = −(−Δ)^{−k−1/2}δ`, `2k + 1 < m`, and
`a_{2k−1} = K_k = (−Δ)^{−k}δ`, `2k < m`, `k ∈ ℤ`; the printed `U*_{−m+2k}` in the second fails
(`section_7_a_printed`). -/
theorem section_7_a {m : ℕ} (hm : 0 < m) (k : ℤ) :
    (2 * k + 1 < m → chainDist m (2 * k) 0 ChainCoeff.a = fun ℓ =>
        -powKernel m (-(2 * k + 1)) 1 0 ℓ) ∧
    (2 * k < m → chainDist m (2 * k - 1) 0 ChainCoeff.a = powKernel m (-(2 * k)) 1 0) := sorry

/-! ### §7: the operator `^βL` -/

/-- **[BDeBDeS13, §7], p. 17**: the kernel `(−Δ)^βH = −2^{2β}Γ((m + 2β + 1)/2)/π^{(m−2β+1)/2}
U*_{−m−2β} = −b_{2β}U*_{−m−2β}` (printed `2^β`, `section_7_kernel_printed`) has the symbol
`(2π|ξ|)^{2β}h` and is the convolution `(−Δ)^βδ ∗ H`, genuine for `Re 2β > −m`. -/
theorem section_7_kernel {m : ℕ} (hm : 0 < m) {β : ℂ} (hβ : -(m : ℝ) < (2 * β).re) :
    powKernel m (2 * β) 0 1 = (fun ℓ => ∑ j : Fin m, (ℓ (CliffordAlgebra.ι
      (euclideanQuadraticForm (m + 1)) (standardBasisVector j.succ)) : ℂ) •
        (-powConstB (EuclideanSpace ℝ (Fin m)) (2 * β) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * β))) ∧
    (∀ ℓ, IsFunctionDist (𝓕 (powKernel m (2 * β) 0 1 ℓ)) fun ξ =>
      powSymbol (2 * β) ξ * chainCoeffEval ℓ ((0 : ℂ) • ChainCoeff.a + (1 : ℂ) • ChainCoeff.b) ξ) ∧
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 1 0)
      (chainDist m (-1) 0 ChainCoeff.b) (powKernel m (2 * β) 0 1) := sorry

/-- **[BDeBDeS13, (7.1)], p. 18**: `(−Δ)ᵏH = ∂^{2k}H` and `(−Δ)^{k+1/2}H = ∂^{2k+1}δ`, `k ∈ ℤ`;
at the level of the operators `^kL = ^{2k}H`, `^{k+1/2}L = ∂^{2k+1}`. -/
theorem formula_7_1 {m : ℕ} (k : ℤ) :
    powKernel m (2 * k) 0 1 = powKernel m (2 * k) (zMinus (2 * k)) (zPlus (2 * k)) ∧
      powKernel m (2 * k + 1) 0 1 =
        powKernel m (2 * k + 1) (zPlus (2 * k + 1)) (zMinus (2 * k + 1)) := sorry

/-- **[BDeBDeS13, Proposition 7.1], p. 18**: `(−Δ)^αH ∗ (−Δ)^βH = (−Δ)^{α+β}δ`, genuine for
`Re 2α, Re 2β, Re 2(α + β) > −m`. -/
theorem proposition_7_1 {m : ℕ} (hm : 0 < m) {α β : ℂ} (hα : -(m : ℝ) < (2 * α).re)
    (hβ : -(m : ℝ) < (2 * β).re) (hαβ : -(m : ℝ) < (2 * (α + β)).re) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * α) 0 1)
      (powKernel m (2 * β) 0 1) (powKernel m (2 * (α + β)) 1 0) := sorry

/-- **[BDeBDeS13, Corollary 7.1], p. 18**: `(−Δ)^βH ∗ (−Δ)^{−β}H = δ`, so `L_β = (−Δ)^{−β}H` is
the fundamental solution of `^βL`, genuine for `|Re 2β| < m`. -/
theorem corollary_7_1 {m : ℕ} (hm : 0 < m) {β : ℂ} (h₁ : -(m : ℝ) < (2 * β).re)
    (h₂ : (2 * β).re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 0 1)
      (powKernel m (2 * -β) 0 1) (chainDist m (-1) 0 ChainCoeff.a) := sorry

/-- **[BDeBDeS13, §7], p. 18**: `L_k = (−Δ)^{−k}H = −2^{−2k}Γ((m − 2k + 1)/2)/π^{(m+2k+1)/2}
U*_{−m+2k}` and `L_{k+1/2} = (−Δ)^{−k−1/2}H = −2^{−2k−1}Γ((m − 2k)/2)/π^{(m+2k+2)/2}
U*_{−m+2k+1}` (printed `2^{−2k+1}`, `section_7_b_printed`), `k ∈ ℤ`, the constants `b_{−2k}`,
`b_{−2k−1}`. -/
theorem section_7_L {m : ℕ} (k : ℤ) :
    powKernel m (-(2 * k)) 0 1 = (fun ℓ => ∑ j : Fin m, (ℓ (CliffordAlgebra.ι
      (euclideanQuadraticForm (m + 1)) (standardBasisVector j.succ)) : ℂ) •
        (-powConstB (EuclideanSpace ℝ (Fin m)) (-(2 * k)) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k))) ∧
    powKernel m (-(2 * k + 1)) 0 1 = fun ℓ => ∑ j : Fin m, (ℓ (CliffordAlgebra.ι
      (euclideanQuadraticForm (m + 1)) (standardBasisVector j.succ)) : ℂ) •
        (-powConstB (EuclideanSpace ℝ (Fin m)) (-(2 * k + 1)) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + (2 * k + 1))) := sorry

/-- **[BDeBDeS13, Proposition 7.2], p. 18**: `H[K_β] = H ∗ (−Δ)^{−β}δ = (−Δ)^{−β}H = L_β`,
genuine for `Re 2β < m`. -/
theorem proposition_7_2 {m : ℕ} (hm : 0 < m) {β : ℂ} (hβ : (2 * β).re < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
      (powKernel m (2 * -β) 1 0) (powKernel m (2 * -β) 0 1) := sorry

/-- **[BDeBDeS13, §7], p. 19**: the boundary values `b_k` are fundamental solutions of `^βL`:
`b_{2k} = −E_{2k+1} = −L_{k+1/2}`, `2k + 1 < m`, and `b_{2k−1} = F_{2k} = L_k`, `2k < m`,
`k ∈ ℤ`. -/
theorem section_7_b {m : ℕ} (hm : 0 < m) (k : ℤ) :
    (2 * k + 1 < m → chainDist m (2 * k) 0 ChainCoeff.b = fun ℓ =>
        -powKernel m (-(2 * k + 1)) 0 1 ℓ) ∧
    (2 * k < m → chainDist m (2 * k - 1) 0 ChainCoeff.b = powKernel m (-(2 * k)) 0 1) := sorry

/-! ### §8: conclusion -/

/-- **[BDeBDeS13, §8], p. 20**, corrected: `∂δ = (−Δ)^{1/2}H` and `(−Δ)^{1/2}δ = ∂H`, and `H`
factors through a `T*` and a `U*` kernel as `H = (−Δ)^{1/2}δ ∗ E₁`, `m ≥ 2`; the printed
`H = (−Δ)^{1/2}δ` fails (`section_8_printed`). -/
theorem section_8 {m : ℕ} (hm : 2 ≤ m) :
    powKernel m 1 0 1 = powKernel m 1 (zPlus 1) (zMinus 1) ∧
      powKernel m 1 1 0 = powKernel m 1 (zMinus 1) (zPlus 1) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m 1 1 0)
        (powKernel m (-1) (zPlus (-1)) (zMinus (-1))) (chainDist m (-1) 0 ChainCoeff.b) := sorry

/-! ### Errata -/

/-- **[BDeBDeS13, Proposition 5.1], p. 13**, as printed: `∂^μH ∗ ∂^νH = ∂^{μ+ν}H`. It fails at
`μ = ν = 0`: `H ∗ H = δ` (`proposition_5_1`). -/
theorem proposition_5_1_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ μ ν : ℂ, -(m : ℝ) < μ.re → -(m : ℝ) < ν.re → -(m : ℝ) < (μ + ν).re →
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m μ (zMinus μ) (zPlus μ))
        (powKernel m ν (zMinus ν) (zPlus ν))
        (powKernel m (μ + ν) (zMinus (μ + ν)) (zPlus (μ + ν))) := sorry

/-- **[BDeBDeS13, §6], p. 16**, as printed: `K_β = (−Δ)^{−β}δ = 2^{−β}Γ((m − 2β)/2)/π^{(m+2β)/2}
T*_{−m+2β}`. It fails at `β = −1/2`: the power of `2` is `2^{−2β}` (`formula_6_3`). -/
theorem section_6_K_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ β : ℂ, (∀ n : ℕ, β ≠ ((m : ℂ) + 2 * n) / 2) →
      (fun ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1)) => (ℓ 1 : ℂ) •
        (((2 : ℂ) ^ (-β) * Complex.Gamma (((m : ℂ) - 2 * β) / 2) *
          ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * β) / 2))⁻¹) •
            tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * β))) = powKernel m (2 * -β) 1 0 := sorry

/-- **[BDeBDeS13, §7], p. 17**, as printed: `a_{2k−1} = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2}
U*_{−m+2k} = K_k`, `2k < m`. It fails at `k = 0`: `a_{−1} = δ` is a `T*`-kernel
(`section_7_a`). -/
theorem section_7_a_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ k : ℤ, 2 * k < m → chainDist m (2 * k - 1) 0 ChainCoeff.a = fun ℓ =>
      ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ)) : ℂ) •
          ((((2 : ℂ) ^ (2 * k))⁻¹ * Complex.Gamma (((m : ℂ) - 2 * k) / 2) *
            ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * k) / 2))⁻¹) •
              uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k)) := sorry

/-- **[BDeBDeS13, §7], p. 17**, as printed: `(−Δ)^βH = −2^βΓ((m + 2β + 1)/2)/π^{(m−2β+1)/2}
U*_{−m−2β}` is `(−Δ)^βδ ∗ H`. It fails at `β = 1/2`: the power of `2` is `2^{2β}`
(`section_7_kernel`). -/
theorem section_7_kernel_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ β : ℂ, -(m : ℝ) < (2 * β).re →
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * β) 1 0)
        (chainDist m (-1) 0 ChainCoeff.b) (fun ℓ => ∑ j : Fin m,
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
            (standardBasisVector j.succ)) : ℂ) • ((-((2 : ℂ) ^ β *
              Complex.Gamma (((m : ℂ) + 2 * β + 1) / 2) *
                ((Real.pi : ℂ) ^ (((m : ℂ) - 2 * β + 1) / 2))⁻¹)) •
                  uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
                    (-(m : ℂ) - 2 * β))) := sorry

/-- **[BDeBDeS13, §7], p. 18**, as printed: `L_β = (−Δ)^{−β}H = −2^{−β}Γ((m − 2β + 1)/2)/
π^{(m+2β+1)/2} U*_{−m+2β}`, the convolution `(−Δ)^{−β}δ ∗ H`. It fails at `β = −1/2`: the power
of `2` is `2^{−2β}` (`section_7_L`). -/
theorem section_7_L_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ β : ℂ, -(m : ℝ) < (2 * -β).re →
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (powKernel m (2 * -β) 1 0)
        (chainDist m (-1) 0 ChainCoeff.b) (fun ℓ => ∑ j : Fin m,
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
            (standardBasisVector j.succ)) : ℂ) • ((-((2 : ℂ) ^ (-β) *
              Complex.Gamma (((m : ℂ) - 2 * β + 1) / 2) *
                ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * β + 1) / 2))⁻¹)) •
                  uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
                    (-(m : ℂ) + 2 * β))) := sorry

/-- **[BDeBDeS13, §7], pp. 18–19**, as printed: `b_{2k} = −L_{k+1/2}` with `L_{k+1/2} =
−2^{−2k+1}Γ((m − 2k)/2)/π^{(m+2k+2)/2} U*_{−m+2k+1}`. It fails at `k = −1`: the power of `2` is
`2^{−2k−1}` (`section_7_b`, `section_7_L`). -/
theorem section_7_b_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ k : ℤ, 2 * k + 1 < m → chainDist m (2 * k) 0 ChainCoeff.b = fun ℓ =>
      ∑ j : Fin m, (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ)) : ℂ) •
          (((2 : ℂ) ^ (-2 * k + 1) * Complex.Gamma (((m : ℂ) - 2 * k) / 2) *
            ((Real.pi : ℂ) ^ (((m : ℂ) + 2 * k + 2) / 2))⁻¹) •
              uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1)
                (-(m : ℂ) + 2 * k + 1)) := sorry

/-- **[BDeBDeS13, §8], p. 20**, as printed: `H = (−Δ)^{1/2}δ`. It fails: `H` is a `U*`-kernel,
`(−Δ)^{1/2}δ` a `T*`-kernel (`section_8`: `H = (−Δ)^{1/2}δ ∗ E₁`). -/
theorem section_8_printed {m : ℕ} (hm : 0 < m) :
    chainDist m (-1) 0 ChainCoeff.b ≠ powKernel m 1 1 0 := sorry

end CliffordAnalysis.Comparator.BDeBDeS13
