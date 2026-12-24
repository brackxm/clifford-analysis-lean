/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.HypersurfaceHarmonicHardy
public import CliffordAnalysis.Hardy.HypersurfaceSzegoCounterexample
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# The comparator challenge: [BDeS08]

Generated from `CliffordAnalysis/Literature/BrackxDeSchepper2008HilbertTransformHypersurface.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology Metric InnerProductSpace

open scoped NNReal ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeS08

variable {n : ℕ}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## §2: Clifford analysis, the basics ([BDeS08, §2], pp. 2–3) -/

/-- **[BDeS08, §2], p. 3**: `eᵢeⱼ + eⱼeᵢ = −2δᵢⱼ`; for vectors `xy + yx = −2⟨x, y⟩`, so
`x ∘ y = ½(xy + yx) = −⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y +
      CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) := sorry

/-- **[BDeS08, §2], p. 3**: `x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_2_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) := sorry

/-- **[BDeS08, §2], p. 3**: `x y = x ∘ y + x ∧ y`. -/
theorem section_2_product {m : ℕ} (x : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorInner x a + vectorOuter x a = CliffordAlgebra.ι (euclideanQuadraticForm m) x * a := sorry

/-- **[BDeS08, §2], p. 3**: `x ∘ y = −∑ⱼ xⱼyⱼ`. -/
theorem section_2_dot_sum {m : ℕ} (x y : Fin m → ℝ) :
    vectorInner x (CliffordAlgebra.ι (euclideanQuadraticForm m) y) =
      (-∑ i, x i * y i) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDeS08, §2], p. 3**: `x² = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDeS08, §2], p. 3**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x := sorry

/-- **[BDeS08, §2], p. 3**: `E(x) = (1/a_m) x̄/|x|ᵐ` is the fundamental solution of `∂`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m := sorry

/-- **[BDeS08, §2], p. 3**: `(∂f)‾ = f̄ ∂̄ = −f̄ ∂`, so `f` is left monogenic iff `f̄` is right
monogenic. -/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) := sorry

/-- **[BDeS08, §2], p. 3**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

/-- **[BDeS08, §2], p. 3**: a monogenic function in `Ω` is harmonic. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω := sorry

/-! ## §3: the Hilbert transform ([BDeS08, §3], pp. 4–5) -/

/-- **[BDeS08, §3], p. 4**: the Cauchy kernel
`C(ζ, x) = (1/a_m) ν̄(ζ)(x̄ − ζ̄)/|x − ζ|ᵐ`, the conjugate of `E(ζ − x) ν(ζ)`. -/
theorem section_3_cauchy_kernel (D : SmoothDomain (n + 1)) (x : EuclideanPoint (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    cauchyKernelFun D x ζ = ((sphereMeasure (n + 1)).real univ)⁻¹ •
      (euclideanNorm (x - 𝔢 ζ) ^ (n + 1))⁻¹ •
        (cliffordConj (cliffordNormal D ζ) * (cliffordConj (ι x) - cliffordConj (ι (𝔢 ζ)))) := sorry

/-- **[BDeS08, §3], p. 4**: `C[u](x) = ⟨C(ζ, x), u(ζ)⟩` for `x ∈ Ω⁺ ∪ Ω⁻`. -/
theorem section_3_cauchy_inner (D : SmoothDomain (n + 1)) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure) :
    cliffordInnerL2 D (cauchyKernelL2 D x) (boundaryL2 D u) = hypersurfaceCauchy D u x := sorry

/-- **[BDeS08, §3 (i)], p. 4**: the Cauchy kernel is right monogenic in `x ≠ ζ`: its factor
`K(x − ζ) = (x − ζ)/|x − ζ|ᵐ` is. -/
theorem section_3_i (ζ : EuclideanPoint (n + 1)) :
    EqOn (smoothRightDirac fun x => cauchyKernel (n + 1) (x - ζ)) 0 {ζ}ᶜ := sorry

/-- **[BDeS08, §3 (ii)], p. 4**: the Cauchy integral is left monogenic in `Ω⁺` and in `Ω⁻`. -/
theorem section_3_ii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : Integrable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) :
    SmoothMonogenicOnNhd (hypersurfaceCauchy D u) (domainBoundary D)ᶜ := sorry

/-- **[BDeS08, §3 (iii)], p. 4**: `lim_{x → ∞} C[u](x) = 0`. -/
theorem section_3_iii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : Integrable (fun ζ => 𝔈 (u ζ)) D.surfaceMeasure) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u)) (cocompact _) (𝓝 0) := sorry

/-- **[BDeS08, §3], p. 4**: `C[1](x) = 1` for `x ∈ Ω⁺`. -/
theorem section_3_cauchy_one_inner (D : SmoothDomain (n + 1)) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) : hypersurfaceCauchy D (fun _ => 1) x = 1 := sorry

/-- **[BDeS08, §3], p. 4**: `C[1](x) = 0` for `x ∈ Ω⁻`. -/
theorem section_3_cauchy_one_outer (D : SmoothDomain (n + 1)) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) : hypersurfaceCauchy D (fun _ => 1) x = 0 := sorry

/-- **[BDeS08, §3], p. 4**: `C[u](x) − u(ξ) = C[u(ζ) − u(ξ)](x)` (with `C[1] = 1` in `Ω⁺`): for
`x ∉ ∂Ω` and a boundary pair `(x, η)`, `C[u](x) = ∫ E(ζ − x) ν(ζ) (u(ζ) − u(η)) dS + C[1](x) u(η)`,
the subtracted integral no longer singular. -/
theorem section_3_subtract (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {x η : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ D.boundary) (hp : (x, η) ∈ boundaryPairs D) :
    cliffordCoordinates (hypersurfaceCauchy D u) (𝔢 x) =
      boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (𝔢 x) ζ) (fun ζ => 𝔈 (u ζ)) x η +
      cliffordMulCoord (n + 1) (cliffordCoordinates (hypersurfaceCauchy D fun _ => 1) (𝔢 x))
        (𝔈 (u η)) := sorry

/-- **[BDeS08, §3], p. 5**: by Cauchy's theorem, `lim_{ε → 0+} ∫_{∂Ω_ε} E(ζ − ξ) dσ_ζ = ½`,
`∂Ω_ε = {ζ ∈ ∂Ω : |ζ − ξ| > ε}`. -/
theorem section_3_half (D : SmoothDomain (n + 1)) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => 𝔈 (hypersurfaceCauchyTrunc D (fun _ => 1) ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • 1))) := sorry

/-- **[BDeS08, §3], p. 5**: the Hilbert transform
`H[u](ξ) = 2 lim_{ε → 0+} ∫_{∂Ω_ε} E(ζ − ξ) dσ_ζ u(ζ)` exists at every `ξ ∈ ∂Ω`. -/
theorem section_3_hilbert (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • 𝔈 (hypersurfaceCauchyTrunc D u ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 (hypersurfaceHilbert D u ξ))) := sorry

/-- **[BDeS08, (3.1)], p. 5**: `lim_{Ω⁺ ∋ x → ξ} C[u](x) = ½ u(ξ) + ½ H[u](ξ)`, `ξ ∈ ∂Ω`. -/
theorem equation_3_1 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := sorry

/-- **[BDeS08, §3], p. 5**: `H[1](ξ) = 1`, `ξ ∈ ∂Ω`. -/
theorem section_3_hilbert_one (D : SmoothDomain (n + 1)) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    hypersurfaceHilbert D (fun _ => 1) ξ = 1 := sorry

/-- **[BDeS08, (3.2)], p. 5**: `lim_{Ω⁻ ∋ x → ξ} C[u](x) = −½ u(ξ) + ½ H[u](ξ)`, `ξ ∈ ∂Ω`. -/
theorem equation_3_2 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (𝔈 (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := sorry

/-- **[BDeS08, §3], p. 5**: `u = C⁺[u] − C⁻[u]`, the jump of the Cauchy integral. -/
theorem section_3_jump (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus f - (hypersurfaceHilbertData D hn).cauchyMinus f =
      f := sorry

/-- **[BDeS08, §3], p. 5**: `H[u] = C⁺[u] + C⁻[u]`. -/
theorem section_3_hilbert_sum (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus f + (hypersurfaceHilbertData D hn).cauchyMinus f =
      hypersurfaceHilbertL2 D hn f := sorry

/-! ## §4: the double-layer potential ([BDeS08, §4], pp. 6–7) -/

/-- **[BDeS08, (4.1)], p. 6**, the kernel: `E(ζ − x) ν(ζ)` splits into the scalar
`(1/a_m)(ζ̄ − x̄) ∘ ν(ζ)/|ζ − x|ᵐ` and the bivector `(1/a_m)(ζ̄ − x̄) ∧ ν(ζ)/|ζ − x|ᵐ`. -/
theorem equation_4_1_kernel (D : SmoothDomain (n + 1)) (x ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 x) * cliffordNormal D ζ =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * gaussKernel D x ζ) • 1 +
        (((sphereMeasure (n + 1)).real univ)⁻¹ * ‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ))) •
          vectorOuter (𝔢 (x - ζ)) (cliffordNormal D ζ) := sorry

/-- **[BDeS08, (4.1)], p. 6**: the splitting of the Cauchy integral into its double-layer part and
its bivector part. -/
theorem equation_4_1 (D : SmoothDomain (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) :
    cliffordCoordinates (hypersurfaceCauchy D u) (𝔢 x) =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • ((∫ ζ, gaussKernel D x ζ • 𝔈 (u ζ)
        ∂D.surfaceMeasure) + ∫ ζ, 𝔈 (cauchyBivectorKernel D x ζ * u ζ) ∂D.surfaceMeasure) := sorry

/-- **[BDeS08, §4], p. 6**: `∇_ζ |ζ − x|^{2−m} = −(m − 2)(ζ − x)/|ζ − x|ᵐ`. -/
theorem section_4_gradient (m : ℕ) {x ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ≠ x) :
    HasGradientAt (fun y => ‖y - x‖ ^ (2 - (m : ℝ)))
      ((-((m : ℝ) - 2) * ‖ζ - x‖ ^ (-(m : ℝ))) • (ζ - x)) ζ := sorry

/-- **[BDeS08, §4], p. 6**: `(ζ̄ − x̄) ∘ ν(ζ)/|ζ − x|ᵐ = −(1/(m − 2)) ∂_ν (|ζ − x|^{2−m})`. -/
theorem section_4_normal_derivative {m : ℕ} (D : SmoothDomain m) {x ζ : EuclideanSpace ℝ (Fin m)}
    (hζ : ζ ≠ x) :
    ⟪gradient (fun y => ‖y - x‖ ^ (2 - (m : ℝ))) ζ, D.normal ζ⟫_ℝ =
      -((m : ℝ) - 2) * gaussKernel D x ζ := sorry

/-- **[BDeS08, (4.2)], p. 6**: `∫_{∂Ω} (ζ − x) ∧ ν(ζ)/|ζ − x|ᵐ dS(ζ) = 0`, `x ∈ Ω⁺ ∪ Ω⁻`. -/
theorem equation_4_2 (D : SmoothDomain (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) :
    ∫ ζ, ‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ)) • 𝔈 (vectorOuter (𝔢 (ζ - x)) (cliffordNormal D ζ))
      ∂D.surfaceMeasure = 0 := sorry

/-- **[BDeS08, (4.3)–(4.4)], p. 6** (Gauss's integral):
`∫_{∂Ω} ∂_ν (1/|ζ − x|^{m−2}) dS(ζ)` is `−(m − 2) a_m` for `x ∈ Ω⁺` and `0` for `x ∈ Ω⁻`. -/
theorem equation_4_3_4 (D : SmoothDomain (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) :
    ∫ ζ, ⟪gradient (fun y => ‖y - x‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ
        ∂D.surfaceMeasure =
      D.inner.indicator
        (fun _ => -(((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ) x := sorry

/-- **[BDeS08, (4.2)–(4.4)], p. 6**, the form behind them: the Gauss kernel integrates to `a_m`
in `Ω⁺` and to `0` in `Ω⁻`, and the bivector part of `C[1]` vanishes. -/
theorem section_4_gauss (D : SmoothDomain (n + 1)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) :
    ∫ ζ, gaussKernel D x ζ ∂D.surfaceMeasure =
        D.inner.indicator (fun _ => (sphereMeasure (n + 1)).real univ) x ∧
      ∫ ζ, 𝔈 (cauchyBivectorKernel D x ζ) ∂D.surfaceMeasure = 0 := sorry

/-- **[BDeS08, §4], p. 6**: the double-layer potential is harmonic in `Ω⁺ ∪ Ω⁻`. -/
theorem section_4_harmonic (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) :
    HarmonicOnNhd (fun x => 𝔈 (doubleLayer D u x)) D.boundaryᶜ := sorry

/-- **[BDeS08, §4], pp. 6–7**: the double-layer potential
`∫_{∂Ω} ∂_ν (1/|ζ − x|^{m−2}) u(ζ) dS(ζ)`, defined also at `ξ ∈ ∂Ω` (its direct value `W̃(ξ)`). -/
theorem section_4_double_layer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    𝔈 (doubleLayer D u x) =
      ∫ ζ, ⟪gradient (fun y => ‖y - x‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ •
        𝔈 (u ζ) ∂D.surfaceMeasure := sorry

/-- **[BDeS08, §4], p. 7**: `W̃(ξ) = −(m − 2) ∫_{∂Ω} (ξ − ζ) ∘ ν(ζ)/|ξ − ζ|ᵐ u(ζ) dS(ζ)`. -/
theorem section_4_direct_value (D : SmoothDomain (n + 1))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    𝔈 (doubleLayer D u x) =
      (-(((n + 1 : ℕ) : ℝ) - 2)) • ∫ ζ, gaussKernel D x ζ • 𝔈 (u ζ) ∂D.surfaceMeasure := sorry

/-- **[BDeS08, §4], p. 7**: the direct value `W̃` is continuous on `∂Ω`. -/
theorem section_4_direct_value_continuous (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ContinuousOn (fun ξ => 𝔈 (doubleLayer D u ξ)) D.boundary := sorry

/-- **[BDeS08, §4], p. 7**: the limit of the double-layer potential from `Ω⁺` is
`−½ (m − 2) a_m u(ξ) + W̃(ξ)`. -/
theorem section_4_jump_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun x => 𝔈 (doubleLayer D u x)) (𝓝[D.inner] ξ)
      (𝓝 ((-(2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ)) • 𝔈 (u ξ) +
        𝔈 (doubleLayer D u ξ))) := sorry

/-- **[BDeS08, §4], p. 7**: the limit of the double-layer potential from `Ω⁻` is
`½ (m − 2) a_m u(ξ) + W̃(ξ)`. -/
theorem section_4_jump_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun x => 𝔈 (doubleLayer D u x)) (𝓝[D.outer] ξ)
      (𝓝 ((2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ) • 𝔈 (u ξ) +
        𝔈 (doubleLayer D u ξ))) := sorry

/-- **[BDeS08, §4], p. 7**: the Hilbert transform contains a scalar and a bivector part,
`H[u](ξ) = −(1/(m − 2))(2/a_m) W̃(ξ) + (2/a_m) Pv ∫ (ξ − ζ) ∧ ν(ζ)/|ξ − ζ|ᵐ u(ζ) dS(ζ)`, the
principal value being taken of the bivector part only; `m ≥ 3`. -/
theorem section_4_scalar_bivector (D : SmoothDomain (n + 1)) (hn : 3 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 * ((sphereMeasure (n + 1)).real univ)⁻¹) •
      ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, 𝔈 (cauchyBivectorKernel D ξ ζ * u ζ) ∂D.surfaceMeasure)
      (𝓝[>] 0)
      (𝓝 (𝔈 (hypersurfaceHilbert D u ξ) +
        (2 * ((sphereMeasure (n + 1)).real univ)⁻¹ / (((n + 1 : ℕ) : ℝ) - 2)) •
          𝔈 (doubleLayer D u ξ))) := sorry

/-- **[BDeS08, (4.5)], p. 7**: `Pv ∫_{∂Ω} (ζ − ξ) ∧ ν(ζ)/|ζ − ξ|ᵐ dS(ζ) = 0`, `ξ ∈ ∂Ω`. -/
theorem equation_4_5 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, ‖ζ - ξ‖ ^ (-((n + 1 : ℕ) : ℝ)) •
      𝔈 (vectorOuter (𝔢 (ζ - ξ)) (cliffordNormal D ζ)) ∂D.surfaceMeasure) (𝓝[>] 0) (𝓝 0) := sorry

/-- **[BDeS08, (4.6)], p. 7**: `∫_{∂Ω} ∂_ν (1/|ζ − ξ|^{m−2}) dS(ζ) = −½ (m − 2) a_m`,
`ξ ∈ ∂Ω`. -/
theorem equation_4_6 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    ∫ ζ, ⟪gradient (fun y => ‖y - ξ‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ
        ∂D.surfaceMeasure =
      -(2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ) := sorry

/-- **[BDeS08, (4.6)], p. 7**, the Gauss-kernel form: `∫_{∂Ω} (ζ̄ − ξ̄) ∘ ν(ζ)/|ζ − ξ|ᵐ dS(ζ) =
a_m/2`, `ξ ∈ ∂Ω`. -/
theorem equation_4_6_gauss (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    ∫ ζ, gaussKernel D ξ ζ ∂D.surfaceMeasure = (sphereMeasure (n + 1)).real univ / 2 := sorry

/-! ## §5: the Hardy spaces `H₂^±(∂Ω)` ([BDeS08, §5], pp. 7–9) -/

/-- **[BDeS08, §5], p. 7**: the Cauchy integral maps `C∞(∂Ω)` into `M∞(Ω⁺)`. -/
theorem section_5_cauchy_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {U : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hU : CliffordSmooth U) :
    MInfinityInner D (hypersurfaceCauchy D fun ζ => U (𝔢 ζ)) := sorry

/-- **[BDeS08, §5], p. 7**: the Cauchy integral maps `C∞(∂Ω)` into `M∞(Ω⁻)`. -/
theorem section_5_cauchy_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {U : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hU : CliffordSmooth U) :
    MInfinityOuter D (hypersurfaceCauchy D fun ζ => U (𝔢 ζ)) := sorry

/-- **[BDeS08, §5], p. 7**: for `u ∈ C∞(∂Ω)`, `C[u]` is `C∞` on `closure Ω⁺`, with boundary
values `C⁺[u]`. -/
theorem section_5_cauchy_inner_smooth (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {U : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hU : CliffordSmooth U) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (hypersurfaceCauchyInnerExt D fun ζ => U (𝔢 ζ)))
      (closure (domainInner D)) := sorry

/-- **[BDeS08, §5], p. 7**: for `u ∈ C∞(∂Ω)`, `C[u]` is `C∞` on `closure Ω⁻`, with boundary
values `C⁻[u]`. -/
theorem section_5_cauchy_outer_smooth (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {U : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hU : CliffordSmooth U) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (hypersurfaceCauchyOuterExt D fun ζ => U (𝔢 ζ)))
      (closure (domainOuter D)) := sorry

/-- **[BDeS08, §5], p. 7**: `H` maps `C∞(∂Ω)` into itself. -/
theorem section_5_hilbert_smooth (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : BoundarySmooth D u) : BoundarySmooth D (hypersurfaceHilbert D u) := sorry

/-- **[BDeS08, §5], p. 7**: `C⁺` maps `C∞(∂Ω)` into itself. -/
theorem section_5_cauchy_plus_smooth (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : BoundarySmooth D u) :
    BoundarySmooth D fun ξ => (2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ := sorry

/-- **[BDeS08, §5], p. 7**: `C⁻` maps `C∞(∂Ω)` into itself. -/
theorem section_5_cauchy_minus_smooth (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : BoundarySmooth D u) :
    BoundarySmooth D fun ξ => -((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ := sorry

/-- **[BDeS08, §5], p. 7**: the extension of `H` to `L₂(∂Ω)` by density agrees with the principal
value on (Lipschitz, in particular smooth) densities. -/
theorem section_5_hilbert_extension (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) :
    hypersurfaceHilbertL2 D hn (boundaryL2 D u) = boundaryL2 D (hypersurfaceHilbert D u) := sorry

/-- **[BDeS08, §5], p. 7**: on `L₂(∂Ω)` the Hilbert transform is the principal value
`2 lim_{t → 0+} ∫_{|ζ − ξ| > t} E(ζ − ξ) ν(ζ) f(ζ) dS(ζ)`, in `L₂(∂Ω)`. -/
theorem section_5_hilbert_pv (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    Tendsto (fun t => hypersurfaceHilbertTruncL2 D f t) (𝓝[>] 0)
      (𝓝 (hypersurfaceHilbertL2 D hn f)) := sorry

/-- **[BDeS08, §5], p. 7**: the Cauchy integral of an `L₂` class extends that of a density. -/
theorem section_5_cauchy_extension (D : SmoothDomain (n + 1))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure) (x : EuclideanPoint (n + 1)) :
    hypersurfaceCauchyL2 D (boundaryL2 D u) x = hypersurfaceCauchy D u x := sorry

/-- **[BDeS08, Theorem 5.1 (i)], p. 8**: `C` maps `L₂(∂Ω)` into `H₂(Ω⁺)`. -/
theorem theorem_5_1_i_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D f ∈ hardyDomainInner D := sorry

/-- **[BDeS08, Theorem 5.1 (i)], p. 8**: `C` maps `L₂(∂Ω)` into `H₂(Ω⁻)`. -/
theorem theorem_5_1_i_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D f ∈ hardyDomainOuter D := sorry

/-- **[BDeS08, Theorem 5.1 (i)], p. 8**: the boundary value of `C[f]` from `Ω⁺` is
`C⁺[f] = ½ f + ½ H[f]`. -/
theorem theorem_5_1_i_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (hypersurfaceCauchyL2 D f)
      ((hypersurfaceHilbertData D hn).cauchyPlus f) := sorry

/-- **[BDeS08, Theorem 5.1 (i)], p. 8**: the boundary value of `C[f]` from `Ω⁻` is
`C⁻[f] = −½ f + ½ H[f]`. -/
theorem theorem_5_1_i_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (hypersurfaceCauchyL2 D f)
      ((hypersurfaceHilbertData D hn).cauchyMinus f) := sorry

/-- **[BDeS08, Theorem 5.1 (ii)], p. 8**: `C⁺` maps `L₂(∂Ω)` into `H₂⁺(∂Ω)`. -/
theorem theorem_5_1_ii_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus f ∈ hardyPlusBoundary D := sorry

/-- **[BDeS08, Theorem 5.1 (ii)], p. 8**: `C⁻` maps `L₂(∂Ω)` into `H₂⁻(∂Ω)`. -/
theorem theorem_5_1_ii_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyMinus f ∈ hardyMinusBoundary D := sorry

/-- **[BDeS08, Theorem 5.1 (iii)], p. 8**: `H` maps `L₂(∂Ω)` onto `L₂(∂Ω)`. -/
theorem theorem_5_1_iii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    Function.Surjective (hypersurfaceHilbertL2 D hn) := sorry

/-- **[BDeS08, Theorem 5.1 (iii)], p. 8**: `H` is bounded: `‖H f‖ ≤ (‖A‖ + √(‖A‖² + 1)) ‖f‖`,
`A` the Kerzman–Stein operator. -/
theorem theorem_5_1_iii_bound (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    ‖hypersurfaceHilbertL2 D hn f‖ ≤ hypersurfaceHilbertBound (D := D) hn * ‖f‖ := sorry

/-- **[BDeS08, Theorem 5.1 (iv)], p. 8**: `H² = 1`. -/
theorem theorem_5_1_iv (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    hypersurfaceHilbertL2 D hn ∘L hypersurfaceHilbertL2 D hn = 1 := sorry

/-- **[BDeS08, Theorem 5.1 (v)], p. 8**: `H* = ν H ν`. -/
theorem theorem_5_1_v (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn) =
      normalMul D ∘L hypersurfaceHilbertL2 D hn ∘L normalMul D := sorry

/-- **[BDeS08, Theorem 5.1 (v)], p. 8**: `H*² = 1`. -/
theorem theorem_5_1_v_sq (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn) ∘L
      ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn) = 1 := sorry

/-- **[BDeS08, Theorem 5.1 (vi)], p. 8**: `H₂⁺(∂Ω)` is the eigenspace of `H` for `1`. -/
theorem theorem_5_1_vi_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {f : HypersurfaceL2 D} : f ∈ hardyPlusBoundary D ↔ hypersurfaceHilbertL2 D hn f = f := sorry

/-- **[BDeS08, Theorem 5.1 (vi)], p. 8**: `H₂⁻(∂Ω)` is the eigenspace of `H` for `−1`. -/
theorem theorem_5_1_vi_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {f : HypersurfaceL2 D} : f ∈ hardyMinusBoundary D ↔ hypersurfaceHilbertL2 D hn f = -f := sorry

/-- **[BDeS08, Theorem 5.1 (vi)], p. 8**, as subspaces: `H₂⁺(∂Ω) = ker(H − 1)`. -/
theorem theorem_5_1_vi_plus_eq (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    hardyPlusBoundary D = (hypersurfaceHilbertData D hn).hardyPlus := sorry

/-- **[BDeS08, Theorem 5.1 (vi)], p. 8**, as subspaces: `H₂⁻(∂Ω) = ker(H + 1)`. -/
theorem theorem_5_1_vi_minus_eq (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    hardyMinusBoundary D = (hypersurfaceHilbertData D hn).hardyMinus := sorry

/-- **[BDeS08, §5], p. 8**: `g ∈ H₂⁺(∂Ω)` iff `C⁺[g] = g`. -/
theorem section_5_plus_iff_cauchyPlus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {g : HypersurfaceL2 D} :
    g ∈ (hypersurfaceHilbertData D hn).hardyPlus ↔
      (hypersurfaceHilbertData D hn).cauchyPlus g = g := sorry

/-- **[BDeS08, §5], p. 8**: `g ∈ H₂⁺(∂Ω)` iff `C⁻[g] = 0`. -/
theorem section_5_plus_iff_cauchyMinus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {g : HypersurfaceL2 D} :
    g ∈ (hypersurfaceHilbertData D hn).hardyPlus ↔
      (hypersurfaceHilbertData D hn).cauchyMinus g = 0 := sorry

/-- **[BDeS08, §5], p. 8**: `g̃ ∈ H₂⁻(∂Ω)` iff `C⁻[g̃] = −g̃`. -/
theorem section_5_minus_iff_cauchyMinus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {g : HypersurfaceL2 D} :
    g ∈ (hypersurfaceHilbertData D hn).hardyMinus ↔
      (hypersurfaceHilbertData D hn).cauchyMinus g = -g := sorry

/-- **[BDeS08, §5], p. 8**: `g̃ ∈ H₂⁻(∂Ω)` iff `C⁺[g̃] = 0`. -/
theorem section_5_minus_iff_cauchyPlus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {g : HypersurfaceL2 D} :
    g ∈ (hypersurfaceHilbertData D hn).hardyMinus ↔
      (hypersurfaceHilbertData D hn).cauchyPlus g = 0 := sorry

/-- **[BDeS08, §5], p. 8**: by Cauchy's theorem, `C[g] = 0` in `Ω⁻` for `g ∈ H₂⁺(∂Ω)`. -/
theorem section_5_cauchy_theorem_plus (D : SmoothDomain (n + 1)) {g : HypersurfaceL2 D}
    (hg : g ∈ hardyPlusBoundary D) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    hypersurfaceCauchyL2 D g x = 0 := sorry

/-- **[BDeS08, §5], p. 8**: `C[g̃] = 0` in `Ω⁺` for `g̃ ∈ H₂⁻(∂Ω)`. -/
theorem section_5_cauchy_theorem_minus (D : SmoothDomain (n + 1)) {g : HypersurfaceL2 D}
    (hg : g ∈ hardyMinusBoundary D) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceCauchyL2 D g x = 0 := sorry

/-- **[BDeS08, §5], p. 8**: `g ∈ H₂⁺(∂Ω)` is identified with its monogenic extension
`C[g] ∈ H₂(Ω⁺)`: every `F ∈ H₂(Ω⁺)` is `C[g]` in `Ω⁺` for exactly one `g ∈ H₂⁺(∂Ω)`. -/
theorem section_5_identification_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : F ∈ hardyDomainInner D) :
    ∃! g, g ∈ hardyPlusBoundary D ∧ EqOn F (hypersurfaceCauchyL2 D g) (domainInner D) := sorry

/-- **[BDeS08, §5], p. 8**: `g̃ ∈ H₂⁻(∂Ω)` is identified with its monogenic extension
`C[−g̃] ∈ H₂(Ω⁻)`. -/
theorem section_5_identification_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : F ∈ hardyDomainOuter D) :
    ∃! g, g ∈ hardyMinusBoundary D ∧
      EqOn F (fun x => -hypersurfaceCauchyL2 D g x) (domainOuter D) := sorry

/-- **[BDeS08, §5], p. 8**: `(C⁺)² = C⁺`, a Hardy projection. -/
theorem section_5_projection_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus ((hypersurfaceHilbertData D hn).cauchyPlus f) =
      (hypersurfaceHilbertData D hn).cauchyPlus f := sorry

/-- **[BDeS08, §5], p. 8**: `(−C⁻)² = −C⁻`, a Hardy projection. -/
theorem section_5_projection_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    -(hypersurfaceHilbertData D hn).cauchyMinus (-(hypersurfaceHilbertData D hn).cauchyMinus f) =
      -(hypersurfaceHilbertData D hn).cauchyMinus f := sorry

/-- **[BDeS08, §5], p. 8**: `C⁺(−C⁻) = 0`. -/
theorem section_5_projection_plus_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus (-(hypersurfaceHilbertData D hn).cauchyMinus f) =
      0 := sorry

/-- **[BDeS08, §5], p. 8**: `(−C⁻)C⁺ = 0`. -/
theorem section_5_projection_minus_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    -(hypersurfaceHilbertData D hn).cauchyMinus ((hypersurfaceHilbertData D hn).cauchyPlus f) =
      0 := sorry

/-- **[BDeS08, §5], p. 8**: the skew direct sum decomposition `L₂(∂Ω) = H₂⁺(∂Ω) ⊕ H₂⁻(∂Ω)`. -/
theorem section_5_skew_decomposition (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsCompl (hardyPlusBoundary D) (hardyMinusBoundary D) := sorry

/-- **[BDeS08, §5], p. 8**: `f = C⁺[f] + (−C⁻)[f]`. -/
theorem section_5_skew_splitting (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus f + -(hypersurfaceHilbertData D hn).cauchyMinus f =
      f := sorry

/-- **[BDeS08, §5], p. 8**: `H₂⁺(∂Ω) = im C⁺`. -/
theorem section_5_range_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    LinearMap.range ((hypersurfaceHilbertData D hn).cauchyPlus :
        HypersurfaceL2 D →ₗ[ℝ] HypersurfaceL2 D) = (hypersurfaceHilbertData D hn).hardyPlus := sorry

/-- **[BDeS08, §5], p. 8**: `H₂⁺(∂Ω) = ker C⁻`. -/
theorem section_5_ker_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    LinearMap.ker ((hypersurfaceHilbertData D hn).cauchyMinus :
        HypersurfaceL2 D →ₗ[ℝ] HypersurfaceL2 D) = (hypersurfaceHilbertData D hn).hardyPlus := sorry

/-- **[BDeS08, §5], p. 8**: `H₂⁻(∂Ω) = im C⁻`. -/
theorem section_5_range_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    LinearMap.range ((hypersurfaceHilbertData D hn).cauchyMinus :
        HypersurfaceL2 D →ₗ[ℝ] HypersurfaceL2 D) = (hypersurfaceHilbertData D hn).hardyMinus := sorry

/-- **[BDeS08, §5], p. 8**: `H₂⁻(∂Ω) = ker C⁺`. -/
theorem section_5_ker_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    LinearMap.ker ((hypersurfaceHilbertData D hn).cauchyPlus :
        HypersurfaceL2 D →ₗ[ℝ] HypersurfaceL2 D) = (hypersurfaceHilbertData D hn).hardyMinus := sorry

/-- **[BDeS08, §5], p. 9**, first example: `H[1] = 1`. -/
theorem section_5_example_hilbert_one (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    hypersurfaceHilbertL2 D hn (boundaryL2 D fun _ => 1) = boundaryL2 D fun _ => 1 := sorry

/-- **[BDeS08, §5], p. 9**, first example: `1 ∈ H₂⁺(∂Ω)`. -/
theorem section_5_example_one_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1))) ∈ hardyPlusBoundary D := sorry

/-- **[BDeS08, §5], p. 9**, first example: `⟨1, 1⟩ = area(∂Ω)`. -/
theorem section_5_example_one_inner (D : SmoothDomain (n + 1)) :
    cliffordInnerL2 D (boundaryL2 D fun _ => 1) (boundaryL2 D fun _ => 1) =
      D.surfaceMeasure.real D.boundary • (1 : EuclideanCliffordAlgebra (n + 1)) := sorry

/-- **[BDeS08, §5], p. 9**, second example: `x/|x|ᵐ = −a_m E(x)`, a Cauchy kernel with pole `0`. -/
theorem section_5_example_position (x : EuclideanPoint (n + 1)) :
    positionKernel x = fundamentalSolution (n + 1) (x - 0) *
      ((-(sphereMeasure (n + 1)).real univ) • (1 : EuclideanCliffordAlgebra (n + 1))) := sorry

/-- **[BDeS08, §5], p. 9**, second example: `x/|x|ᵐ = −a_m E(x − 0)` is left monogenic in
`ℝᵐ ∖ {0}`. -/
theorem section_5_example_position_monogenic :
    EqOn (smoothDirac fun y => fundamentalSolution (n + 1) (y - 0) *
      ((-(sphereMeasure (n + 1)).real univ) • (1 : EuclideanCliffordAlgebra (n + 1)))) 0 {0}ᶜ := sorry

/-- **[BDeS08, §5], p. 9**, second example: `x/|x|ᵐ` vanishes at infinity. -/
theorem section_5_example_position_tendsto (hn : 2 ≤ n + 1) :
    Tendsto (cliffordCoordinates fun y => fundamentalSolution (n + 1) (y - 0) *
      ((-(sphereMeasure (n + 1)).real univ) • (1 : EuclideanCliffordAlgebra (n + 1))))
      (cocompact _) (𝓝 0) := sorry

/-- **[BDeS08, §5], p. 9**, second example, `0 ∈ Ω⁺`: `ζ/|ζ|ᵐ ∈ H₂⁻(∂Ω)`. -/
theorem section_5_example_position_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) :
    (boundaryL2 D fun ζ => positionKernel (𝔢 ζ)) ∈ hardyMinusBoundary D := sorry

/-- **[BDeS08, §5], p. 9**, second example, `0 ∈ Ω⁺`: `C[ζ/|ζ|ᵐ] = 0` in `Ω⁺`. -/
theorem section_5_example_position_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) : hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x = 0 := sorry

/-- **[BDeS08, §5], p. 9**, second example, `0 ∈ Ω⁺`, corrected: `C[ζ/|ζ|ᵐ] = −x/|x|ᵐ` in `Ω⁻`
(the printed `x/|x|ᵐ` is `section_5_example_position_outer_printed`). -/
theorem section_5_example_position_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) :
    hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x = -positionKernel x := sorry

/-- **[BDeS08, §5], p. 9**, second example, `0 ∈ Ω⁺`: `H[ζ/|ζ|ᵐ] = −ζ/|ζ|ᵐ`, `ζ ∈ ∂Ω`. -/
theorem section_5_example_position_hilbert (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => positionKernel (𝔢 ζ)) ξ = -positionKernel (𝔢 ξ) := sorry

/-- **[BDeS08, §5], p. 9**, second example when `0 ∈ Ω⁻` (excluded by the paper's tacit
`0 ∈ Ω⁺`): `ζ/|ζ|ᵐ ∈ H₂⁺(∂Ω)`. -/
theorem section_5_example_position_mem_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) :
    (boundaryL2 D fun ζ => positionKernel (𝔢 ζ)) ∈ hardyPlusBoundary D := sorry

/-- **[BDeS08, §5], p. 9**, second example when `0 ∈ Ω⁻`: `H[ζ/|ζ|ᵐ] = ζ/|ζ|ᵐ`. -/
theorem section_5_example_position_hilbert_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => positionKernel (𝔢 ζ)) ξ = positionKernel (𝔢 ξ) := sorry

/-- **[BDeS08, §5], p. 9**, second example when `0 ∈ Ω⁻`: `C[ζ/|ζ|ᵐ] = x/|x|ᵐ` in `Ω⁺`. -/
theorem section_5_example_position_inner_outer (D : SmoothDomain (n + 1))
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x = positionKernel x := sorry

/-! ## §6: the orthogonal decomposition of `L₂(∂Ω)` ([BDeS08, §6], pp. 9–12) -/

/-- **[BDeS08, §6], p. 9**: `L₂(∂Ω) = H₂⁺(∂Ω) ⊕ H₂⁺(∂Ω)^⊥`, `H₂⁺(∂Ω)` being closed. -/
theorem section_6_decomposition (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsCompl (hypersurfaceHilbertData D hn).hardyPlus (hypersurfaceHilbertData D hn).hardyPlusᗮ := sorry

/-- **[BDeS08, §6], p. 9**: the Szegő kernel exists: exactly one `S(·, x) ∈ H₂⁺(∂Ω)` has
`⟨S(ζ, x), g(ζ)⟩ = C[g](x) = ⟨C(ζ, x), g(ζ)⟩` for all `g ∈ H₂⁺(∂Ω)`. -/
theorem section_6_szego_kernel (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) :
    ∃! S, S ∈ hardyPlusBoundary D ∧ ∀ g ∈ hardyPlusBoundary D,
      cliffordInnerL2 D S g = cliffordInnerL2 D (cauchyKernelL2 D x) g := sorry

/-- **[BDeS08, §6], p. 10**: the Szegő kernel is the kernel of `P`:
`⟨S(ζ, x), f(ζ)⟩ = P[f](x)`, `P[f]` identified with `C[P[f]]`. -/
theorem section_6_projection_kernel (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (szegoKernelL2 D hn x) f =
      cliffordInnerL2 D (cauchyKernelL2 D x) ((hypersurfaceHilbertData D hn).P f) := sorry

/-- **[BDeS08, Proposition 6.1], p. 10**: `S(ζ, x) = P[C(ζ, x)]` reproduces `H₂⁺(∂Ω)` as
`C(ζ, x)` does: `⟨P[C(·, x)], g⟩ = ⟨C(·, x), g⟩` for `g ∈ H₂⁺(∂Ω)`. -/
theorem proposition_6_1 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (x : EuclideanPoint (n + 1))
    {g : HypersurfaceL2 D} (hg : g ∈ hardyPlusBoundary D) :
    cliffordInnerL2 D (szegoKernelL2 D hn x) g = cliffordInnerL2 D (cauchyKernelL2 D x) g := sorry

/-- **[BDeS08, Proposition 6.2], p. 10**: the Szegő kernel is Hermitean symmetric,
`S(x, y) = S(y, x)‾`. -/
theorem proposition_6_2 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (x y : EuclideanPoint (n + 1)) :
    hypersurfaceSzegoKernel D hn x y = cliffordConj (hypersurfaceSzegoKernel D hn y x) := sorry

/-- **[BDeS08, Proposition 6.3], p. 10**: `S(x, x) > 0` for `x ∈ Ω⁺`, every `m`, read in the
Clifford `*`-order: `S(x, x)` is self-conjugate, `S(x, x) = ⟨S(ζ, x), S(ζ, x)⟩ = ∫ S̄ S dS(ζ)`, and
`[c̄ S(x, x) c]₀ = ‖S(·, x) c‖² > 0` for every `c ≠ 0` in `ℝ_{0,m}`. -/
theorem proposition_6_3 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceSzegoKernel D hn x x = cliffordConj (hypersurfaceSzegoKernel D hn x x) ∧
      hypersurfaceSzegoKernel D hn x x =
        cliffordInnerL2 D (szegoKernelL2 D hn x) (szegoKernelL2 D hn x) ∧
      ∀ c : EuclideanCliffordAlgebra (n + 1), c ≠ 0 →
        0 < cliffordScalarCoord (n + 1) (cliffordConj c * hypersurfaceSzegoKernel D hn x x * c) := sorry

/-- **[BDeS08, Proposition 6.3], p. 10**, `m ≤ 3`, as printed: `S(x, x) = ∫ |S(ζ, x)|² dS(ζ)` is
a positive real number for `x ∈ Ω⁺`. -/
theorem proposition_6_3_scalar (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (hm : n + 1 ≤ 3)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceSzegoKernel D hn x x = algebraMap ℝ _ (‖szegoKernelL2 D hn x‖ ^ 2) ∧
      0 < ‖szegoKernelL2 D hn x‖ ^ 2 := sorry

/-- **[BDeS08, Proposition 6.3], p. 10**, as printed, read as a positive real number:
the assertion fails in every ambient dimension at least four. -/
theorem proposition_6_3_positive_real_printed (hn : 2 ≤ n + 1) (hm : 4 ≤ n + 1) :
    ¬ (∀ (D : SmoothDomain (n + 1)) (x : EuclideanPoint (n + 1)),
      x ∈ domainInner D →
        ∃ r : ℝ, 0 < r ∧ hypersurfaceSzegoKernel D hn x x = algebraMap ℝ _ r) := sorry

/-- **[BDeS08, Proposition 6.3], p. 10**, every `m`: the scalar part of `S(x, x)` is positive for
`x ∈ Ω⁺`. -/
theorem proposition_6_3_scalar_part (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    0 < cliffordScalarCoord (n + 1) (hypersurfaceSzegoKernel D hn x x) := sorry

/-- **[BDeS08, Proposition 6.3], p. 10**, every `m`: `S(x, x)` has no parts of grade `1`, `2`,
`3`. -/
theorem proposition_6_3_grades (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) {T : Finset (Fin (n + 1))}
    (h1 : 1 ≤ T.card) (h3 : T.card ≤ 3) : 𝔈 (hypersurfaceSzegoKernel D hn x x) T = 0 := sorry

/-- **[BDeS08, proof of Proposition 6.3], p. 10**: `∫_{∂Ω} S(ζ, x)‾ dS(ζ) = ⟨S, 1⟩ = C[1](x) = 1`
for `x ∈ Ω⁺`. -/
theorem proposition_6_3_integral (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    (κ).symm (∫ ζ, cliffordConjE2 (n + 1) (szegoKernelL2 D hn x ζ) ∂D.surfaceMeasure) = 1 := sorry

/-- **[BDeS08, proof of Proposition 6.3], p. 10**: `S(ζ, x) = 0` for a.e. `ζ` is impossible,
`x ∈ Ω⁺`. -/
theorem proposition_6_3_ne_zero (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) : szegoKernelL2 D hn x ≠ 0 := sorry

/-- **[BDeS08, proof of Proposition 6.3], p. 10**: `S(x, x) = S(x, x)‾ = ⟨S(ζ, x), S(ζ, x)⟩`. -/
theorem proposition_6_3_self (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) :
    hypersurfaceSzegoKernel D hn x x = cliffordConj (hypersurfaceSzegoKernel D hn x x) ∧
      hypersurfaceSzegoKernel D hn x x =
        cliffordInnerL2 D (szegoKernelL2 D hn x) (szegoKernelL2 D hn x) := sorry

/-- **[BDeS08, proof of Proposition 6.3], p. 11**, where it holds: `ā a = |a|² ≥ 0` for `a` a
scalar plus a simple bivector `u v`. -/
theorem proposition_6_3_simple {m : ℕ} (α : ℝ) (u v : EuclideanPoint m) :
    ∃ r : ℝ, 0 ≤ r ∧
      cliffordConj (algebraMap ℝ (EuclideanCliffordAlgebra m) α +
          CliffordAlgebra.ι (euclideanQuadraticForm m) u *
            CliffordAlgebra.ι (euclideanQuadraticForm m) v) *
        (algebraMap ℝ (EuclideanCliffordAlgebra m) α +
          CliffordAlgebra.ι (euclideanQuadraticForm m) u *
            CliffordAlgebra.ι (euclideanQuadraticForm m) v) =
        algebraMap ℝ (EuclideanCliffordAlgebra m) r := sorry

/-- **[BDeS08, (6.1)], p. 11**: `C[f](x) = ⟨C(ζ, x), f(ζ)⟩`. -/
theorem equation_6_1_cauchy (D : SmoothDomain (n + 1)) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) (f : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D f x = cliffordInnerL2 D (cauchyKernelL2 D x) f := sorry

/-- **[BDeS08, (6.1)], p. 11**: `⟨C, f⟩ = ⟨P[C], P[f]⟩ + ⟨P^⊥[C], P^⊥[f]⟩`. -/
theorem equation_6_1 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D f g = cliffordInnerL2 D ((hypersurfaceHilbertData D hn).P f)
      ((hypersurfaceHilbertData D hn).P g) + cliffordInnerL2 D
        ((hypersurfaceHilbertData D hn).Pperp f) ((hypersurfaceHilbertData D hn).Pperp g) := sorry

/-- **[BDeS08, (6.1)], p. 11**, `x ∈ Ω⁺` (every `x`):
`C[f](x) = ⟨S(ζ, x), P[f]⟩ + ⟨P^⊥[C(ζ, x)], P^⊥[f]⟩`. -/
theorem equation_6_1_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (cauchyKernelL2 D x) f =
      cliffordInnerL2 D (szegoKernelL2 D hn x) ((hypersurfaceHilbertData D hn).P f) +
        cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Pperp (cauchyKernelL2 D x))
          ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, (6.1)], p. 11**, `x ∈ Ω⁻`: `C[f](x) = ⟨P^⊥[C(ζ, x)], P^⊥[f]⟩`. -/
theorem equation_6_1_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (cauchyKernelL2 D x) f =
      cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Pperp (cauchyKernelL2 D x))
        ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §6], p. 11**: `C(ζ, x) = ν(ζ) E(ζ − x)`. -/
theorem section_6_cauchy_kernel (D : SmoothDomain (n + 1)) (x : EuclideanPoint (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    cauchyKernelFun D x ζ = cliffordNormal D ζ * fundamentalSolution (n + 1) (𝔢 ζ - x) := sorry

/-- **[BDeS08, §6], p. 11**: for `x ∈ Ω⁻` the Cauchy kernel belongs to `H₂⁺(∂Ω)^⊥`. -/
theorem section_6_cauchy_kernel_orthogonal (D : SmoothDomain (n + 1))
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    cauchyKernelL2 D x ∈ (hardyPlusBoundary D)ᗮ := sorry

/-- **[BDeS08, §6], p. 11**: for `x ∈ Ω⁻`, `C(ζ, x) = P^⊥[C(ζ, x)]`. -/
theorem section_6_Pperp_cauchy_kernel (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    (hypersurfaceHilbertData D hn).Pperp (cauchyKernelL2 D x) = cauchyKernelL2 D x := sorry

/-- **[BDeS08, §6], p. 11**: for `x ∈ Ω⁻`, `P[C(ζ, x)] = 0`. -/
theorem section_6_P_cauchy_kernel (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) : szegoKernelL2 D hn x = 0 := sorry

/-- **[BDeS08, §6], p. 11**: for `x ∈ Ω⁻`, `E(ζ − x) ∈ H₂⁺(∂Ω)`. -/
theorem section_6_fundamental_solution (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (𝔢 ζ - x)) ∈ hardyPlusBoundary D := sorry

/-- **[BDeS08, §6], p. 11**: `C[P[f]] = 0` in `Ω⁻`. -/
theorem section_6_cauchy_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    hypersurfaceCauchyL2 D ((hypersurfaceHilbertData D hn).P f) x = 0 := sorry

/-- **[BDeS08, §6], p. 11**: `P[f] = H[P[f]]`. -/
theorem section_6_hilbert_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceHilbertL2 D hn ((hypersurfaceHilbertData D hn).P f) =
      (hypersurfaceHilbertData D hn).P f := sorry

/-- **[BDeS08, §6], p. 11**: `P[f] = C⁺[P[f]]`. -/
theorem section_6_cauchyPlus_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus ((hypersurfaceHilbertData D hn).P f) =
      (hypersurfaceHilbertData D hn).P f := sorry

/-- **[BDeS08, §6], p. 11**: `C⁻[P[f]] = 0`. -/
theorem section_6_cauchyMinus_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyMinus ((hypersurfaceHilbertData D hn).P f) = 0 := sorry

/-- **[BDeS08, Proposition 6.4], p. 11**: `h ∈ H₂⁺(∂Ω)^⊥` iff `H*[h] = −h`. -/
theorem proposition_6_4 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ ↔ (hypersurfaceHilbertData D hn).Hstar h = -h := sorry

/-- **[BDeS08, §6], p. 12**: a non-zero `h ∈ H₂⁺(∂Ω)^⊥` is not the boundary value of a function
left monogenic in `Ω⁺`. -/
theorem section_6_no_extension (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hardyPlusBoundary D)ᗮ) (h0 : h ≠ 0) :
    ¬∃ F, SmoothMonogenicOnNhd F (domainInner D) ∧ HasInnerBoundaryValue D F h := sorry

/-- **[BDeS08, Proposition 6.5], p. 12**: `g ∈ H₂⁺(∂Ω)` iff `ν g ∈ H₂⁺(∂Ω)^⊥`. -/
theorem proposition_6_5 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D} :
    g ∈ (hypersurfaceHilbertData D hn).hardyPlus ↔
      normalMul D g ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ := sorry

/-- **[BDeS08, Proposition 6.5], p. 12**, "and vice versa": `h ∈ H₂⁺(∂Ω)^⊥` iff `ν h ∈ H₂⁺(∂Ω)`. -/
theorem proposition_6_5_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ ↔
      normalMul D h ∈ (hypersurfaceHilbertData D hn).hardyPlus := sorry

/-- **[BDeS08, Corollary 6.6], p. 12**: `ν H₂⁺(∂Ω) = H₂⁺(∂Ω)^⊥`. -/
theorem corollary_6_6 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (hypersurfaceHilbertData D hn).hardyPlus.map (normalMul D : HypersurfaceL2 D →ₗ[ℝ] _) =
      (hypersurfaceHilbertData D hn).hardyPlusᗮ := sorry

/-- **[BDeS08, Corollary 6.6], p. 12**: `ν H₂⁺(∂Ω)^⊥ = H₂⁺(∂Ω)`. -/
theorem corollary_6_6_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (hypersurfaceHilbertData D hn).hardyPlusᗮ.map (normalMul D : HypersurfaceL2 D →ₗ[ℝ] _) =
      (hypersurfaceHilbertData D hn).hardyPlus := sorry


/-! ## §7: the Kerzman–Stein operator ([BDeS08, §7], pp. 12–15) -/

/-- **[BDeS08, Proposition 7.1], p. 12**: `H ν` is self-adjoint. -/
theorem proposition_7_1_H_ν (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsSelfAdjoint (hypersurfaceHilbertL2 D hn ∘L normalMul D) := sorry

/-- **[BDeS08, Proposition 7.1], p. 12**: `ν H` is self-adjoint. -/
theorem proposition_7_1_ν_H (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsSelfAdjoint (normalMul D ∘L hypersurfaceHilbertL2 D hn) := sorry

/-- **[BDeS08, Proposition 7.1], p. 12**: `ν H*` is self-adjoint. -/
theorem proposition_7_1_ν_Hstar (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsSelfAdjoint (normalMul D ∘L (hypersurfaceHilbertData D hn).Hstar) := sorry

/-- **[BDeS08, Proposition 7.1], p. 12**: `H* ν` is self-adjoint. -/
theorem proposition_7_1_Hstar_ν (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsSelfAdjoint ((hypersurfaceHilbertData D hn).Hstar ∘L normalMul D) := sorry

/-- **[BDeS08, Proposition 7.1 (i)], p. 12**: `(ν H)² = H* H`. -/
theorem proposition_7_1_i (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).ν ((hypersurfaceHilbertData D hn).H
        ((hypersurfaceHilbertData D hn).ν ((hypersurfaceHilbertData D hn).H f))) =
      (hypersurfaceHilbertData D hn).Hstar ((hypersurfaceHilbertData D hn).H f) := sorry

/-- **[BDeS08, Proposition 7.1 (i)], p. 12**: `(H* ν)² = H* H`. -/
theorem proposition_7_1_i' (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Hstar
        (normalMul D ((hypersurfaceHilbertData D hn).Hstar (normalMul D f))) =
      (hypersurfaceHilbertData D hn).Hstar (hypersurfaceHilbertL2 D hn f) := sorry

/-- **[BDeS08, Proposition 7.1 (ii)], p. 12**: `(ν H*)² = H H*`. -/
theorem proposition_7_1_ii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    normalMul D ((hypersurfaceHilbertData D hn).Hstar
        (normalMul D ((hypersurfaceHilbertData D hn).Hstar f))) =
      hypersurfaceHilbertL2 D hn ((hypersurfaceHilbertData D hn).Hstar f) := sorry

/-- **[BDeS08, Proposition 7.1 (ii)], p. 12**: `(H ν)² = H H*`. -/
theorem proposition_7_1_ii' (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceHilbertL2 D hn (normalMul D (hypersurfaceHilbertL2 D hn (normalMul D f))) =
      hypersurfaceHilbertL2 D hn ((hypersurfaceHilbertData D hn).Hstar f) := sorry

/-- **[BDeS08, Proposition 7.1 (iii)], p. 12**: `(ν H)(H ν) = −1`. -/
theorem proposition_7_1_iii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    normalMul D (hypersurfaceHilbertL2 D hn (hypersurfaceHilbertL2 D hn (normalMul D f))) = -f := sorry

/-- **[BDeS08, Proposition 7.1 (iii)], p. 12**: `(H ν)(ν H) = −1`. -/
theorem proposition_7_1_iii' (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).H ((hypersurfaceHilbertData D hn).ν
      ((hypersurfaceHilbertData D hn).ν ((hypersurfaceHilbertData D hn).H f))) = -f := sorry

/-- **[BDeS08, Proposition 7.1 (iv)], p. 12**: `(ν H*)(H* ν) = −1`. -/
theorem proposition_7_1_iv (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    normalMul D ((hypersurfaceHilbertData D hn).Hstar
      ((hypersurfaceHilbertData D hn).Hstar (normalMul D f))) = -f := sorry

/-- **[BDeS08, Proposition 7.1 (iv)], p. 12**: `(H* ν)(ν H*) = −1`. -/
theorem proposition_7_1_iv' (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Hstar
      (normalMul D (normalMul D ((hypersurfaceHilbertData D hn).Hstar f))) = -f := sorry

/-- **[BDeS08, Proposition 7.1 (v)], p. 12**: `⟨H ν f, H ν g⟩ = ⟨H* f, H* g⟩`. -/
theorem proposition_7_1_v (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f g : HypersurfaceL2 D) :
    ⟪hypersurfaceHilbertL2 D hn (normalMul D f), hypersurfaceHilbertL2 D hn (normalMul D g)⟫_ℝ =
      ⟪(hypersurfaceHilbertData D hn).Hstar f, (hypersurfaceHilbertData D hn).Hstar g⟫_ℝ := sorry

/-- **[BDeS08, Proposition 7.1 (v)], p. 12**: `⟨H* f, H* g⟩ = ⟨ν H* f, ν H* g⟩`. -/
theorem proposition_7_1_v' (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f g : HypersurfaceL2 D) :
    ⟪(hypersurfaceHilbertData D hn).Hstar f, (hypersurfaceHilbertData D hn).Hstar g⟫_ℝ =
      ⟪normalMul D ((hypersurfaceHilbertData D hn).Hstar f),
        normalMul D ((hypersurfaceHilbertData D hn).Hstar g)⟫_ℝ := sorry

/-- **[BDeS08, Proposition 7.1 (vi)], p. 13**: `⟨H* ν f, H* ν g⟩ = ⟨H f, H g⟩`. -/
theorem proposition_7_1_vi (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f g : HypersurfaceL2 D) :
    ⟪(hypersurfaceHilbertData D hn).Hstar (normalMul D f),
        (hypersurfaceHilbertData D hn).Hstar (normalMul D g)⟫_ℝ =
      ⟪hypersurfaceHilbertL2 D hn f, hypersurfaceHilbertL2 D hn g⟫_ℝ := sorry

/-- **[BDeS08, Proposition 7.1 (vi)], p. 13**: `⟨H f, H g⟩ = ⟨ν H f, ν H g⟩`. -/
theorem proposition_7_1_vi' (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f g : HypersurfaceL2 D) :
    ⟪hypersurfaceHilbertL2 D hn f, hypersurfaceHilbertL2 D hn g⟫_ℝ =
      ⟪normalMul D (hypersurfaceHilbertL2 D hn f), normalMul D (hypersurfaceHilbertL2 D hn g)⟫_ℝ := sorry

/-- **[BDeS08, §7], p. 13**: `ν ∈ H₂⁺(∂Ω)^⊥`, since `1 ∈ H₂⁺(∂Ω)`. -/
theorem section_7_normal_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    normalMul D (boundaryL2 D fun _ => 1) ∈ (hardyPlusBoundary D)ᗮ := sorry

/-- **[BDeS08, §7], p. 13**: `H*[ν] = −ν`. -/
theorem section_7_hstar_normal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (hypersurfaceHilbertData D hn).Hstar (normalMul D (boundaryL2 D fun _ => 1)) =
      -normalMul D (boundaryL2 D fun _ => 1) := sorry

/-- **[BDeS08, §7 (i)], p. 13**: `⟨ν, ν⟩ = ⟨1, 1⟩ = area(∂Ω)`. -/
theorem section_7_i (D : SmoothDomain (n + 1)) :
    cliffordInnerL2 D (normalMul D (boundaryL2 D fun _ => 1))
        (normalMul D (boundaryL2 D fun _ => 1)) =
      D.surfaceMeasure.real D.boundary • (1 : EuclideanCliffordAlgebra (n + 1)) := sorry

/-- **[BDeS08, §7 (ii)], p. 13**: `⟨ν, H ν⟩ = ⟨H* ν, ν⟩ = −area(∂Ω)`. -/
theorem section_7_ii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    ⟪normalMul D (boundaryL2 D fun _ => 1),
        hypersurfaceHilbertL2 D hn (normalMul D (boundaryL2 D fun _ => 1))⟫_ℝ =
      -D.surfaceMeasure.real D.boundary := sorry

/-- **[BDeS08, §7 (iii)], p. 13**: `‖H ν‖ = ‖H* 1‖`. -/
theorem section_7_iii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    ‖hypersurfaceHilbertL2 D hn (normalMul D (boundaryL2 D fun _ => 1))‖ =
      ‖(hypersurfaceHilbertData D hn).Hstar (boundaryL2 D fun _ => 1)‖ := sorry

/-- **[BDeS08, §7], p. 13**: `P[ν f] = ν P^⊥[f]`. -/
theorem section_7_P_ν (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P (normalMul D f) =
      normalMul D ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §7], p. 13**: `P^⊥[ν f] = ν P[f]`. -/
theorem section_7_Pperp_ν (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Pperp (normalMul D f) =
      normalMul D ((hypersurfaceHilbertData D hn).P f) := sorry

/-- **[BDeS08, §7], p. 13**: `P[f] = −ν P^⊥[ν f]`. -/
theorem section_7_P_eq (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P f =
      -normalMul D ((hypersurfaceHilbertData D hn).Pperp (normalMul D f)) := sorry

/-- **[BDeS08, §7], p. 13**: `P^⊥[f] = −ν P[ν f]`. -/
theorem section_7_Pperp_eq (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Pperp f =
      -normalMul D ((hypersurfaceHilbertData D hn).P (normalMul D f)) := sorry

/-- **[BDeS08, §7], p. 13**: `f = P[f] − ν P[ν f]`. -/
theorem section_7_f_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P f -
      normalMul D ((hypersurfaceHilbertData D hn).P (normalMul D f)) = f := sorry

/-- **[BDeS08, §7], p. 13**: `f = −ν P^⊥[ν f] + P^⊥[f]`. -/
theorem section_7_f_Pperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    -normalMul D ((hypersurfaceHilbertData D hn).Pperp (normalMul D f)) +
      (hypersurfaceHilbertData D hn).Pperp f = f := sorry

/-- **[BDeS08, §7], p. 13**: `ν f = P[ν f] + ν P[f]`. -/
theorem section_7_νf_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P (normalMul D f) +
      normalMul D ((hypersurfaceHilbertData D hn).P f) = normalMul D f := sorry

/-- **[BDeS08, §7], p. 13**: `ν f = ν P^⊥[f] + P^⊥[ν f]`. -/
theorem section_7_νf_Pperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    normalMul D ((hypersurfaceHilbertData D hn).Pperp f) +
      (hypersurfaceHilbertData D hn).Pperp (normalMul D f) = normalMul D f := sorry

/-- **[BDeS08, §7], p. 13**: `H[f] = H[P[f]] + H[P^⊥[f]] = P[f] + H[P^⊥[f]]`. -/
theorem section_7_H_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceHilbertL2 D hn f = (hypersurfaceHilbertData D hn).P f +
      hypersurfaceHilbertL2 D hn ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §7], p. 13**: `½(1 − H)[f] = ½(1 − H)[P^⊥[f]]`. -/
theorem section_7_half_one_sub_H (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    ((1 / 2 : ℝ) • (1 - hypersurfaceHilbertL2 D hn)) f =
      ((1 / 2 : ℝ) • (1 - hypersurfaceHilbertL2 D hn)) ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §7], p. 13**: `½(1 + H*)[f] = ½(1 + H*)[P[f]]`, i.e. `D⁻[f] = D⁻[P[f]]`. -/
theorem section_7_half_one_add_Hstar (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dMinus f =
      (hypersurfaceHilbertData D hn).dMinus ((hypersurfaceHilbertData D hn).P f) := sorry

/-- **[BDeS08, §7 (i)], p. 13**: `(D⁻)² = D⁻`. -/
theorem section_7_D_i (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dMinus ((hypersurfaceHilbertData D hn).dMinus f) =
      (hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §7 (ii)], p. 14**: `(−D⁺)² = −D⁺`. -/
theorem section_7_D_ii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    -(hypersurfaceHilbertData D hn).dPlus (-(hypersurfaceHilbertData D hn).dPlus f) =
      -(hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7 (iii)], p. 14**: `D⁺ D⁻ = 0`. -/
theorem section_7_D_iii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dPlus ((hypersurfaceHilbertData D hn).dMinus f) = 0 := sorry

/-- **[BDeS08, §7 (iii)], p. 14**: `D⁻ D⁺ = 0`. -/
theorem section_7_D_iii' (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dMinus ((hypersurfaceHilbertData D hn).dPlus f) = 0 := sorry

/-- **[BDeS08, §7], p. 14**: `h ∈ H₂⁺(∂Ω)^⊥` iff `D⁻[h] = 0`. -/
theorem section_7_orthogonal_iff_dMinus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ ↔ (hypersurfaceHilbertData D hn).dMinus h = 0 := sorry

/-- **[BDeS08, §7], p. 14**: `h ∈ H₂⁺(∂Ω)^⊥` iff `D⁺[h] = −h`. -/
theorem section_7_orthogonal_iff_dPlus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ ↔ (hypersurfaceHilbertData D hn).dPlus h = -h := sorry

/-- **[BDeS08, §7], p. 14**: `C⁺* = D⁻`. -/
theorem section_7_adjoint_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    ContinuousLinearMap.adjoint (hypersurfaceHilbertData D hn).cauchyPlus =
      (hypersurfaceHilbertData D hn).dMinus := sorry

/-- **[BDeS08, §7], p. 14**: `C⁻* = D⁺`. -/
theorem section_7_adjoint_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    ContinuousLinearMap.adjoint (hypersurfaceHilbertData D hn).cauchyMinus =
      (hypersurfaceHilbertData D hn).dPlus := sorry

/-- **[BDeS08, §7], p. 14**: `⟨C⁺[f], D⁺[f]⟩ = 0`. -/
theorem section_7_inner_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    ⟪(hypersurfaceHilbertData D hn).cauchyPlus f, (hypersurfaceHilbertData D hn).dPlus f⟫_ℝ = 0 := sorry

/-- **[BDeS08, §7], p. 14**: `⟨C⁻[f], D⁻[f]⟩ = 0`. -/
theorem section_7_inner_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    ⟪(hypersurfaceHilbertData D hn).cauchyMinus f, (hypersurfaceHilbertData D hn).dMinus f⟫_ℝ =
      0 := sorry

/-- **[BDeS08, §7], p. 14**: `D⁺[f] ∈ H₂⁺(∂Ω)^⊥`. -/
theorem section_7_dPlus_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dPlus f ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ := sorry

/-- **[BDeS08, §7], p. 14**: `D⁻[f] ∈ H₂⁻(∂Ω)^⊥`. -/
theorem section_7_dMinus_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dMinus f ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ := sorry

/-- **[BDeS08, §7], p. 14**: `1 = D⁻ − D⁺` (and `1 = C⁺ − C⁻`, `section_3_jump`). -/
theorem section_7_one (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dMinus f - (hypersurfaceHilbertData D hn).dPlus f = f := sorry

/-- **[BDeS08, §7], p. 14**: `H* = D⁺ + D⁻` (and `H = C⁺ + C⁻`, `section_3_hilbert_sum`). -/
theorem section_7_hstar (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).dPlus f + (hypersurfaceHilbertData D hn).dMinus f =
      (hypersurfaceHilbertData D hn).Hstar f := sorry

/-- **[BDeS08, §7], p. 14**: `A = C⁺ − D⁻`. -/
theorem section_7_A_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).ks f =
      (hypersurfaceHilbertData D hn).cauchyPlus f - (hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §7], p. 14**: `A = C⁻ − D⁺`. -/
theorem section_7_A_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).ks f =
      (hypersurfaceHilbertData D hn).cauchyMinus f - (hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `A = C⁺ − C⁺*`. -/
theorem section_7_A_plus_adjoint (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (hypersurfaceHilbertData D hn).ks = (hypersurfaceHilbertData D hn).cauchyPlus -
      ContinuousLinearMap.adjoint (hypersurfaceHilbertData D hn).cauchyPlus := sorry

/-- **[BDeS08, §7], p. 14**: `A = C⁻ − C⁻*`. -/
theorem section_7_A_minus_adjoint (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (hypersurfaceHilbertData D hn).ks = (hypersurfaceHilbertData D hn).cauchyMinus -
      ContinuousLinearMap.adjoint (hypersurfaceHilbertData D hn).cauchyMinus := sorry

/-- **[BDeS08, §7], p. 14**: `B = C⁺ + D⁺`. -/
theorem section_7_B_plus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).B f =
      (hypersurfaceHilbertData D hn).cauchyPlus f + (hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `B = C⁻ + D⁻`. -/
theorem section_7_B_minus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).B f =
      (hypersurfaceHilbertData D hn).cauchyMinus f + (hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §7], p. 14**: `B = ½(H + H*)` is self-adjoint. -/
theorem section_7_B_selfAdjoint (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsSelfAdjoint (hypersurfaceHilbertData D hn).B := sorry

/-- **[BDeS08, §7], p. 14**: `1 + A = C⁺ − D⁺`. -/
theorem section_7_one_add_A (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (1 + (hypersurfaceHilbertData D hn).ks) f =
      (hypersurfaceHilbertData D hn).cauchyPlus f - (hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `−1 + A = C⁻ − D⁻`. -/
theorem section_7_neg_one_add_A (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (-1 + (hypersurfaceHilbertData D hn).ks) f =
      (hypersurfaceHilbertData D hn).cauchyMinus f - (hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §7], p. 14**: `1 + B = C⁺ + D⁻`. -/
theorem section_7_one_add_B (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (1 + (hypersurfaceHilbertData D hn).B) f =
      (hypersurfaceHilbertData D hn).cauchyPlus f + (hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §7], p. 14**: `−1 + B = C⁻ + D⁺`. -/
theorem section_7_neg_one_add_B (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (-1 + (hypersurfaceHilbertData D hn).B) f =
      (hypersurfaceHilbertData D hn).cauchyMinus f + (hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7], pp. 14–15**: the Kerzman–Stein formula `P(1 + A) = C⁺`. -/
theorem section_7_kerzman_stein (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P ((1 + (hypersurfaceHilbertData D hn).ks) f) =
      (hypersurfaceHilbertData D hn).cauchyPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `P C⁺ = C⁺`. -/
theorem section_7_P_cauchyPlus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P ((hypersurfaceHilbertData D hn).cauchyPlus f) =
      (hypersurfaceHilbertData D hn).cauchyPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `P B = C⁺`. -/
theorem section_7_P_B (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P ((hypersurfaceHilbertData D hn).B f) =
      (hypersurfaceHilbertData D hn).cauchyPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `P^⊥(1 + A) = −D⁺`. -/
theorem section_7_Pperp_one_add_A (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Pperp ((1 + (hypersurfaceHilbertData D hn).ks) f) =
      -(hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `P^⊥ D⁺ = D⁺`. -/
theorem section_7_Pperp_dPlus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Pperp ((hypersurfaceHilbertData D hn).dPlus f) =
      (hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7], p. 14**: `P^⊥ B = D⁺`, so `P^⊥(1 + A) = −P^⊥ B`. -/
theorem section_7_Pperp_B (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Pperp ((hypersurfaceHilbertData D hn).B f) =
      (hypersurfaceHilbertData D hn).dPlus f := sorry

/-- **[BDeS08, §7], p. 15**: `A = ½(H − H*)` is the integral operator of the non-singular kernel
`(1/a_m)((ξ − ζ) ν(ζ) + ν(ξ)(ξ − ζ))/|ξ − ζ|ᵐ`. -/
theorem section_7_A_kernel_op (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    kerzmanSteinOp D hn = (1 / 2 : ℝ) • (hypersurfaceHilbertL2 D hn -
      ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn)) := sorry

/-- **[BDeS08, §7], p. 15**: on Lipschitz densities,
`A[f](ξ) = (1/a_m) Pv ∫ (ξ − ζ)/|ξ − ζ|ᵐ ν(ζ) f(ζ) dS − (1/a_m) Pv ∫ ν(ξ) (ξ − ζ)/|ξ − ζ|ᵐ ν(ζ)
ν(ζ) f(ζ) dS = ∫ A(ξ, ζ) f(ζ) dS(ζ)`, the last integral absolutely convergent. -/
theorem section_7_A_lipschitz (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    ∫ ζ, kerzmanSteinKernelCLM D ξ ζ (κ (u ζ)) ∂D.surfaceMeasure =
      κ ((2 : ℝ)⁻¹ • (hypersurfaceHilbert D u ξ -
        cliffordNormal D ξ * hypersurfaceHilbert D (fun ζ => cliffordNormal D ζ * u ζ) ξ)) := sorry

/-- **[BDeS08, §7], p. 15**: the kernel of `A` is
`(1/a_m)((ξ − ζ) ν(ζ) + ν(ξ)(ξ − ζ))/|ξ − ζ|ᵐ`. -/
theorem section_7_A_kernel (D : SmoothDomain (n + 1)) (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    kerzmanSteinKernel D ξ ζ =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ))) •
        (ι (𝔢 (ξ - ζ)) * cliffordNormal D ζ + cliffordNormal D ξ * ι (𝔢 (ξ - ζ))) := sorry

/-- **[BDeS08, §7], p. 15**: the kernel of `A` is
`(1/a_m)((ξ − ζ) ∘ (ν(ζ) + ν(ξ)) + (ξ − ζ) ∧ (ν(ζ) − ν(ξ)))/|ξ − ζ|ᵐ`. -/
theorem section_7_A_kernel' (D : SmoothDomain (n + 1)) (ξ ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    kerzmanSteinKernel D ξ ζ =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * ‖ξ - ζ‖ ^ (-((n + 1 : ℕ) : ℝ))) •
        (vectorInner (𝔢 (ξ - ζ)) (cliffordNormal D ζ + cliffordNormal D ξ) +
          vectorOuter (𝔢 (ξ - ζ)) (cliffordNormal D ζ - cliffordNormal D ξ)) := sorry

/-- **[BDeS08, §7], p. 15**: the kernel of `A` is no longer singular: `|A(ξ, ζ)| ≤ C |ξ − ζ|^{2−m}`
on `∂Ω × ∂Ω`. -/
theorem section_7_A_kernel_bound (D : SmoothDomain (n + 1)) : ∃ C, 0 ≤ C ∧ ∀ ξ ∈ D.boundary,
    ∀ ζ ∈ D.boundary, ξ ≠ ζ →
      ‖𝔈 (kerzmanSteinKernel D ξ ζ)‖ ≤ C * ‖ξ - ζ‖ ^ (-((n : ℝ) - 1)) := sorry

/-- **[BDeS08, §7], p. 15**: the kernel operator is the Kerzman–Stein operator `½(H − H*)`. -/
theorem section_7_A_eq (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    kerzmanSteinOp D hn = (hypersurfaceHilbertData D hn).ks := sorry

/-- **[BDeS08, §7], p. 15**: `A P = −D⁺ P`. -/
theorem section_7_A_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).ks ((hypersurfaceHilbertData D hn).P f) =
      -(hypersurfaceHilbertData D hn).dPlus ((hypersurfaceHilbertData D hn).P f) := sorry

/-- **[BDeS08, §7], p. 15**: `B P = D⁻ P`. -/
theorem section_7_B_P (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).B ((hypersurfaceHilbertData D hn).P f) =
      (hypersurfaceHilbertData D hn).dMinus ((hypersurfaceHilbertData D hn).P f) := sorry

/-- **[BDeS08, §7], p. 15**: for `g ∈ H₂⁺(∂Ω)`, `A[g] ∈ H₂⁺(∂Ω)^⊥`. -/
theorem section_7_A_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D}
    (hg : g ∈ (hypersurfaceHilbertData D hn).hardyPlus) :
    (hypersurfaceHilbertData D hn).ks g ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ := sorry

/-- **[BDeS08, §7], p. 15**: for `g ∈ H₂⁺(∂Ω)`, `B[g] ∈ H₂⁻(∂Ω)^⊥`. -/
theorem section_7_B_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D}
    (hg : g ∈ (hypersurfaceHilbertData D hn).hardyPlus) :
    (hypersurfaceHilbertData D hn).B g ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ := sorry

/-- **[BDeS08, §7], p. 15**: `A P^⊥ = C⁺ P^⊥`. -/
theorem section_7_A_Pperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).ks ((hypersurfaceHilbertData D hn).Pperp f) =
      (hypersurfaceHilbertData D hn).cauchyPlus ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §7], p. 15**: `C⁺ P^⊥ = (1 + B) P^⊥`. -/
theorem section_7_cauchyPlus_Pperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus ((hypersurfaceHilbertData D hn).Pperp f) =
      (1 + (hypersurfaceHilbertData D hn).B) ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §7], p. 15**: `B P^⊥ = C⁻ P^⊥`. -/
theorem section_7_B_Pperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).B ((hypersurfaceHilbertData D hn).Pperp f) =
      (hypersurfaceHilbertData D hn).cauchyMinus ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §7], p. 15**: `C⁻ P^⊥ = (−1 + A) P^⊥`. -/
theorem section_7_cauchyMinus_Pperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyMinus ((hypersurfaceHilbertData D hn).Pperp f) =
      (-1 + (hypersurfaceHilbertData D hn).ks) ((hypersurfaceHilbertData D hn).Pperp f) := sorry

/-- **[BDeS08, §7], p. 15**: for `h ∈ H₂⁺(∂Ω)^⊥`, `A[h] = (1 + B)[h]`. -/
theorem section_7_A_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ) :
    (hypersurfaceHilbertData D hn).ks h = (1 + (hypersurfaceHilbertData D hn).B) h := sorry

/-- **[BDeS08, §7], p. 15**: for `h ∈ H₂⁺(∂Ω)^⊥`, `A[h] ∈ H₂⁺(∂Ω)`. -/
theorem section_7_A_orthogonal_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ) :
    (hypersurfaceHilbertData D hn).ks h ∈ (hypersurfaceHilbertData D hn).hardyPlus := sorry

/-- **[BDeS08, §7], p. 15**: for `h ∈ H₂⁺(∂Ω)^⊥`, `B[h] = (−1 + A)[h]`. -/
theorem section_7_B_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ) :
    (hypersurfaceHilbertData D hn).B h = (-1 + (hypersurfaceHilbertData D hn).ks) h := sorry

/-- **[BDeS08, §7], p. 15**: for `h ∈ H₂⁺(∂Ω)^⊥`, `B[h] ∈ H₂⁻(∂Ω)`. -/
theorem section_7_B_orthogonal_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ) :
    (hypersurfaceHilbertData D hn).B h ∈ (hypersurfaceHilbertData D hn).hardyMinus := sorry

/-! ## §8: a second orthogonal decomposition of `L₂(∂Ω)` ([BDeS08, §8], pp. 15–17) -/

/-- **[BDeS08, §8], p. 15**: `L₂(∂Ω) = H₂⁻(∂Ω) ⊕ H₂⁻(∂Ω)^⊥`. -/
theorem section_8_decomposition (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsCompl (hypersurfaceHilbertData D hn).hardyMinus (hypersurfaceHilbertData D hn).hardyMinusᗮ := sorry

/-- **[BDeS08, Proposition 8.1 (i)], p. 16**: `g̃ ∈ H₂⁻(∂Ω)` iff `H[g̃] = −g̃`, iff `C⁺[g̃] = 0`,
iff `C⁻[g̃] = −g̃`. -/
theorem proposition_8_1_i (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D} :
    (g ∈ (hypersurfaceHilbertData D hn).hardyMinus ↔ hypersurfaceHilbertL2 D hn g = -g) ∧
      (g ∈ (hypersurfaceHilbertData D hn).hardyMinus ↔
        (hypersurfaceHilbertData D hn).cauchyPlus g = 0) ∧
      (g ∈ (hypersurfaceHilbertData D hn).hardyMinus ↔
        (hypersurfaceHilbertData D hn).cauchyMinus g = -g) := sorry

/-- **[BDeS08, Proposition 8.1 (ii)], p. 16**: `h̃ ∈ H₂⁻(∂Ω)^⊥` iff `H*[h̃] = h̃`. -/
theorem proposition_8_1_ii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ ↔ (hypersurfaceHilbertData D hn).Hstar h = h := sorry

/-- **[BDeS08, Proposition 8.1 (ii)], p. 16**: `h̃ ∈ H₂⁻(∂Ω)^⊥` iff `D⁺[h̃] = 0`. -/
theorem proposition_8_1_ii_dPlus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ ↔ (hypersurfaceHilbertData D hn).dPlus h = 0 := sorry

/-- **[BDeS08, Proposition 8.1 (ii)], p. 16**: `h̃ ∈ H₂⁻(∂Ω)^⊥` iff `D⁻[h̃] = h̃`. -/
theorem proposition_8_1_ii_dMinus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ ↔ (hypersurfaceHilbertData D hn).dMinus h = h := sorry

/-- **[BDeS08, §8], p. 16**: a non-zero `h̃ ∈ H₂⁻(∂Ω)^⊥` is not the boundary value of a function
left monogenic in `Ω⁻` and vanishing at infinity. -/
theorem section_8_no_extension (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hardyMinusBoundary D)ᗮ) (h0 : h ≠ 0) :
    ¬∃ F, SmoothMonogenicOnNhd F (domainOuter D) ∧
      Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0) ∧ HasOuterBoundaryValue D F h := sorry

/-- **[BDeS08, Proposition 8.2], p. 16**: `g̃ ∈ H₂⁻(∂Ω)` iff `ν g̃ ∈ H₂⁻(∂Ω)^⊥`. -/
theorem proposition_8_2 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D} :
    g ∈ (hypersurfaceHilbertData D hn).hardyMinus ↔
      normalMul D g ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ := sorry

/-- **[BDeS08, Proposition 8.2], p. 16**, "and vice versa": `h̃ ∈ H₂⁻(∂Ω)^⊥` iff
`ν h̃ ∈ H₂⁻(∂Ω)`. -/
theorem proposition_8_2_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} :
    h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ ↔
      normalMul D h ∈ (hypersurfaceHilbertData D hn).hardyMinus := sorry

/-- **[BDeS08, Corollary 8.3], p. 16**: `ν H₂⁻(∂Ω) = H₂⁻(∂Ω)^⊥`. -/
theorem corollary_8_3 (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (hypersurfaceHilbertData D hn).hardyMinus.map (normalMul D : HypersurfaceL2 D →ₗ[ℝ] _) =
      (hypersurfaceHilbertData D hn).hardyMinusᗮ := sorry

/-- **[BDeS08, Corollary 8.3], p. 16**: `ν H₂⁻(∂Ω)^⊥ = H₂⁻(∂Ω)`. -/
theorem corollary_8_3_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    (hypersurfaceHilbertData D hn).hardyMinusᗮ.map (normalMul D : HypersurfaceL2 D →ₗ[ℝ] _) =
      (hypersurfaceHilbertData D hn).hardyMinus := sorry

/-- **[BDeS08, §8], p. 16**: `T(ζ, x) = −Q[C(ζ, x)]` reproduces `H₂⁻(∂Ω)`:
`⟨T(ζ, x), g̃(ζ)⟩ = ⟨C(ζ, x), −g̃(ζ)⟩ = C[−g̃](x)`. -/
theorem section_8_T_reproducing (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) {g : HypersurfaceL2 D} (hg : g ∈ hardyMinusBoundary D) :
    cliffordInnerL2 D (szegoKernelOuterL2 D hn x) g =
      cliffordInnerL2 D (cauchyKernelL2 D x) (-g) := sorry

/-- **[BDeS08, §8], p. 16**: `T` is the unique element of `H₂⁻(∂Ω)` with this reproducing
property. -/
theorem section_8_T_unique (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) :
    ∃! T, T ∈ hardyMinusBoundary D ∧ ∀ g ∈ hardyMinusBoundary D,
      cliffordInnerL2 D T g = cliffordInnerL2 D (cauchyKernelL2 D x) (-g) := sorry

/-- **[BDeS08, §8], p. 16**: `T` is the kernel of `Q`: `⟨T(ζ, x), f(ζ)⟩ = Q[f](x)`, `Q[f]`
identified with `C[−Q[f]]`. -/
theorem section_8_T_projection (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (szegoKernelOuterL2 D hn x) f =
      cliffordInnerL2 D (cauchyKernelL2 D x) (-(hypersurfaceHilbertData D hn).Q f) := sorry

/-- **[BDeS08, §8], p. 16**: `⟨C, f⟩ = ⟨Q[C], Q[f]⟩ + ⟨Q^⊥[C], Q^⊥[f]⟩`. -/
theorem section_8_inner_Q (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D f g = cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Q f)
      ((hypersurfaceHilbertData D hn).Q g) + cliffordInnerL2 D
        ((hypersurfaceHilbertData D hn).Qperp f) ((hypersurfaceHilbertData D hn).Qperp g) := sorry

/-- **[BDeS08, §8], p. 16**: for `x ∈ Ω⁺`, `C[f](x) = ⟨Q^⊥[C(ζ, x)], Q^⊥[f]⟩`. -/
theorem section_8_cauchy_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (cauchyKernelL2 D x) f =
      cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Qperp (cauchyKernelL2 D x))
        ((hypersurfaceHilbertData D hn).Qperp f) := sorry

/-- **[BDeS08, §8], p. 17**: for `x ∈ Ω⁺` the Cauchy kernel belongs to `H₂⁻(∂Ω)^⊥`. -/
theorem section_8_cauchy_kernel_orthogonal (D : SmoothDomain (n + 1))
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    cauchyKernelL2 D x ∈ (hardyMinusBoundary D)ᗮ := sorry

/-- **[BDeS08, §8], p. 17**: for `x ∈ Ω⁺`, `Q[C(ζ, x)] = 0`. -/
theorem section_8_Q_cauchy_kernel (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    (hypersurfaceHilbertData D hn).Q (cauchyKernelL2 D x) = 0 := sorry

/-- **[BDeS08, §8], p. 17**: for `x ∈ Ω⁺`, `Q^⊥[C(ζ, x)] = C(ζ, x)`. -/
theorem section_8_Qperp_cauchy_kernel (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    (hypersurfaceHilbertData D hn).Qperp (cauchyKernelL2 D x) = cauchyKernelL2 D x := sorry

/-- **[BDeS08, §8], p. 17**: for `x ∈ Ω⁺`, `E(ζ − x) ∈ H₂⁻(∂Ω)`. -/
theorem section_8_fundamental_solution (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (𝔢 ζ - x)) ∈ hardyMinusBoundary D := sorry

/-- **[BDeS08, §8], p. 17**: `Q(−1 + A) = C⁻`. -/
theorem section_8_Q_neg_one_add_A (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Q ((-1 + (hypersurfaceHilbertData D hn).ks) f) =
      (hypersurfaceHilbertData D hn).cauchyMinus f := sorry

/-- **[BDeS08, §8], p. 17**: `Q C⁻ = C⁻`. -/
theorem section_8_Q_cauchyMinus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Q ((hypersurfaceHilbertData D hn).cauchyMinus f) =
      (hypersurfaceHilbertData D hn).cauchyMinus f := sorry

/-- **[BDeS08, §8], p. 17**: `Q B = C⁻`. -/
theorem section_8_Q_B (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Q ((hypersurfaceHilbertData D hn).B f) =
      (hypersurfaceHilbertData D hn).cauchyMinus f := sorry

/-- **[BDeS08, §8], p. 17**: `Q^⊥(−1 + A) = −D⁻`. -/
theorem section_8_Qperp_neg_one_add_A (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Qperp ((-1 + (hypersurfaceHilbertData D hn).ks) f) =
      -(hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §8], p. 17**: `Q^⊥ D⁻ = D⁻`. -/
theorem section_8_Qperp_dMinus (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Qperp ((hypersurfaceHilbertData D hn).dMinus f) =
      (hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §8], p. 17**: `Q^⊥ B = D⁻`, so `Q^⊥(−1 + A) = −Q^⊥ B`. -/
theorem section_8_Qperp_B (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Qperp ((hypersurfaceHilbertData D hn).B f) =
      (hypersurfaceHilbertData D hn).dMinus f := sorry

/-- **[BDeS08, §8], p. 17**: `A Q = −D⁻ Q`. -/
theorem section_8_A_Q (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).ks ((hypersurfaceHilbertData D hn).Q f) =
      -(hypersurfaceHilbertData D hn).dMinus ((hypersurfaceHilbertData D hn).Q f) := sorry

/-- **[BDeS08, §8], p. 17**: `B Q = D⁺ Q`. -/
theorem section_8_B_Q (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).B ((hypersurfaceHilbertData D hn).Q f) =
      (hypersurfaceHilbertData D hn).dPlus ((hypersurfaceHilbertData D hn).Q f) := sorry

/-- **[BDeS08, §8], p. 17**: for `g̃ ∈ H₂⁻(∂Ω)`, `A[g̃] ∈ H₂⁻(∂Ω)^⊥`. -/
theorem section_8_A_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D}
    (hg : g ∈ (hypersurfaceHilbertData D hn).hardyMinus) :
    (hypersurfaceHilbertData D hn).ks g ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ := sorry

/-- **[BDeS08, §8], p. 17**: for `g̃ ∈ H₂⁻(∂Ω)`, `B[g̃] ∈ H₂⁺(∂Ω)^⊥`. -/
theorem section_8_B_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D}
    (hg : g ∈ (hypersurfaceHilbertData D hn).hardyMinus) :
    (hypersurfaceHilbertData D hn).B g ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ := sorry

/-- **[BDeS08, §8], p. 17**: `A Q^⊥ = C⁻ Q^⊥`. -/
theorem section_8_A_Qperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).ks ((hypersurfaceHilbertData D hn).Qperp f) =
      (hypersurfaceHilbertData D hn).cauchyMinus ((hypersurfaceHilbertData D hn).Qperp f) := sorry

/-- **[BDeS08, §8], p. 17**: `C⁻ Q^⊥ = −(1 − B) Q^⊥`. -/
theorem section_8_cauchyMinus_Qperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyMinus ((hypersurfaceHilbertData D hn).Qperp f) =
      -((1 - (hypersurfaceHilbertData D hn).B) ((hypersurfaceHilbertData D hn).Qperp f)) := sorry

/-- **[BDeS08, §8], p. 17**: `B Q^⊥ = C⁺ Q^⊥`. -/
theorem section_8_B_Qperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).B ((hypersurfaceHilbertData D hn).Qperp f) =
      (hypersurfaceHilbertData D hn).cauchyPlus ((hypersurfaceHilbertData D hn).Qperp f) := sorry

/-- **[BDeS08, §8], p. 17**: `C⁺ Q^⊥ = (1 + A) Q^⊥`. -/
theorem section_8_cauchyPlus_Qperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).cauchyPlus ((hypersurfaceHilbertData D hn).Qperp f) =
      (1 + (hypersurfaceHilbertData D hn).ks) ((hypersurfaceHilbertData D hn).Qperp f) := sorry

/-- **[BDeS08, §8], p. 17**: for `h̃ ∈ H₂⁻(∂Ω)^⊥`, `A[h̃] = (−1 + B)[h̃]`. -/
theorem section_8_A_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ) :
    (hypersurfaceHilbertData D hn).ks h = (-1 + (hypersurfaceHilbertData D hn).B) h := sorry

/-- **[BDeS08, §8], p. 17**: for `h̃ ∈ H₂⁻(∂Ω)^⊥`, `A[h̃] ∈ H₂⁻(∂Ω)`. -/
theorem section_8_A_orthogonal_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ) :
    (hypersurfaceHilbertData D hn).ks h ∈ (hypersurfaceHilbertData D hn).hardyMinus := sorry

/-- **[BDeS08, §8], p. 17**: for `h̃ ∈ H₂⁻(∂Ω)^⊥`, `B[h̃] = (1 + A)[h̃]`. -/
theorem section_8_B_orthogonal (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ) :
    (hypersurfaceHilbertData D hn).B h = (1 + (hypersurfaceHilbertData D hn).ks) h := sorry

/-- **[BDeS08, §8], p. 17**: for `h̃ ∈ H₂⁻(∂Ω)^⊥`, `B[h̃] ∈ H₂⁺(∂Ω)`. -/
theorem section_8_B_orthogonal_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hypersurfaceHilbertData D hn).hardyMinusᗮ) :
    (hypersurfaceHilbertData D hn).B h ∈ (hypersurfaceHilbertData D hn).hardyPlus := sorry

/-! ## §9: extension of the unit normal ([BDeS08, §9], pp. 17–20) -/

/-- **[BDeS08, §9], pp. 17–18**: on an open neighbourhood `∂Ω̃` of `∂Ω` the field
`N = ∂ρ/|∂ρ|` is smooth, `|∂ρ| ≠ 0`, `|N| = 1` (`N² = −1`) and `N = ν` on `∂Ω`. -/
theorem section_9_normal_extension {m : ℕ} (D : SmoothDomain m) :
    ∃ U : Set (EuclideanPoint m), IsOpen U ∧ domainBoundary D ⊆ U ∧
      CliffordSmoothOn (normalExtension D) U ∧
      (∀ x ∈ U, definingDirac D x ≠ 0 ∧ normalExtension D x * normalExtension D x = -1 ∧
        normalExtension D x =
          ‖gradient D.ρ ((euclideanSpaceEquiv m).symm x)‖⁻¹ • definingDirac D x) ∧
      ∀ ξ ∈ D.boundary, normalExtension D (euclideanSpaceEquiv m ξ) = cliffordNormal D ξ := sorry

/-- **[BDeS08, §9], p. 17**: `ν(ξ) = ∂ρ(ξ)/|∂ρ(ξ)|`, `|∂ρ| = |∇ρ|`. -/
theorem section_9_normal {m : ℕ} (D : SmoothDomain m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordNormal D ξ = ‖gradient D.ρ ξ‖⁻¹ • definingDirac D (euclideanSpaceEquiv m ξ) := sorry

/-- **[BDeS08, §9], p. 18**: `N(x) = ∂ρ(x)/|∂ρ(x)|`. -/
theorem section_9_N {m : ℕ} (D : SmoothDomain m) (x : EuclideanPoint m) :
    normalExtension D x =
      ‖gradient D.ρ ((euclideanSpaceEquiv m).symm x)‖⁻¹ • definingDirac D x := sorry

/-- **[BDeS08, §9], p. 18**: `(∂ρ)² = −|∇ρ|²`, so `|∂ρ| = |∇ρ|`. -/
theorem section_9_dirac_rho {m : ℕ} (D : SmoothDomain m) (x : EuclideanPoint m) :
    definingDirac D x * definingDirac D x =
      -(‖gradient D.ρ ((euclideanSpaceEquiv m).symm x)‖ ^ 2) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDeS08, §9], p. 18**: `|∂ρ(x)| ≠ 0` in the neighbourhood `∂Ω̃` of `∂Ω`. -/
theorem section_9_dirac_rho_ne_zero {m : ℕ} (D : SmoothDomain m) {x : EuclideanPoint m}
    (hx : x ∈ normalCollar D) : definingDirac D x ≠ 0 := sorry

/-- **[BDeS08, §9 (ii)], p. 17**: `|N(x)| = 1`, i.e. `N(x)² = −1`, in `∂Ω̃`. -/
theorem section_9_normal_sq {m : ℕ} (D : SmoothDomain m) {x : EuclideanPoint m}
    (hx : x ∈ normalCollar D) : normalExtension D x * normalExtension D x = -1 := sorry

/-- **[BDeS08, §9], p. 18**: `F₁ = C[P[f]]` is left monogenic in `Ω⁺` (and off `∂Ω`). -/
theorem section_9_F₁_monogenic (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    SmoothMonogenicOnNhd (szegoExtensionMonogenic D hn f) (domainBoundary D)ᶜ := sorry

/-- **[BDeS08, §9], p. 18**: `F₁` vanishes in `Ω⁻`. -/
theorem section_9_F₁_zero (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) : szegoExtensionMonogenic D hn f x = 0 := sorry

/-- **[BDeS08, §9], p. 18**: `lim_{Ω⁺ ∋ x → ξ} F₁(x) = P[f](ξ)`. -/
theorem section_9_F₁_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (szegoExtensionMonogenic D hn f)
      ((hypersurfaceHilbertData D hn).P f) := sorry

/-- **[BDeS08, §9], p. 18**: `lim_{Ω⁻ ∋ x → ξ} F₁(x) = 0`. -/
theorem section_9_F₁_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (szegoExtensionMonogenic D hn f) 0 := sorry

/-- **[BDeS08, §9], p. 18**: `F₂ = N C[P[ν f]]` vanishes in `∂Ω̃⁻`. -/
theorem section_9_F₂_zero (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) : szegoExtensionNormal D hn f x = 0 := sorry

/-- **[BDeS08, §9], p. 18**: `lim_{∂Ω̃⁺ ∋ x → ξ} F₂(x) = ν(ξ) P[ν f](ξ) = −P^⊥[f](ξ)`. -/
theorem section_9_F₂_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (szegoExtensionNormal D hn f)
      (normalMul D ((hypersurfaceHilbertData D hn).P (normalMul D f))) := sorry

/-- **[BDeS08, §9], p. 18**: `lim_{∂Ω̃⁻ ∋ x → ξ} F₂(x) = 0`. -/
theorem section_9_F₂_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (szegoExtensionNormal D hn f) 0 := sorry

/-- **[BDeS08, §9], p. 18**: `F = F₁ − F₂` vanishes in `∂Ω̃⁻`. -/
theorem section_9_F_zero (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) : szegoExtension D hn f x = 0 := sorry

/-- **[BDeS08, §9], p. 18**: `lim_{∂Ω̃⁺ ∋ x → ξ} F(x) = P[f](ξ) − ν(ξ) P[ν f](ξ) = f(ξ)`. -/
theorem section_9_F_inner (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (szegoExtension D hn f) f := sorry

/-- **[BDeS08, §9], p. 18**: `lim_{∂Ω̃⁻ ∋ x → ξ} F(x) = 0`. -/
theorem section_9_F_outer (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (szegoExtension D hn f) 0 := sorry

/-- **[BDeS08, §9], p. 18**: `F` is not left monogenic in `∂Ω̃` (for some `f`). -/
theorem section_9_F_not_monogenic (hn : 2 ≤ n + 1) :
    ∃ (D : SmoothDomain (n + 1)) (f : HypersurfaceL2 D),
      ¬ SmoothMonogenicOnNhd (szegoExtension D hn f) (normalCollar D \ domainBoundary D) := sorry

/-- **[BDeS08, §9], p. 18**, the other case: for `f ∈ H₂⁺(∂Ω)`, `F = C[f]` off `∂Ω`, so `F` is
left monogenic there. -/
theorem section_9_F_of_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {f : HypersurfaceL2 D}
    (hf : f ∈ hardyPlusBoundary D) {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    szegoExtension D hn f x = hypersurfaceCauchyL2 D f x := sorry

/-- **[BDeS08, §9], p. 18**: `∂* N = −N ∂` for `∂* = N ∂ N`, where `N² = −1`. -/
theorem section_9_diracStar_mul {m : ℕ} {N F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hN : ∀ y ∈ U, N y * N y = -1) :
    Set.EqOn (diracStar N fun y => N y * F y) (fun x => -(N x * smoothDirac F x)) U := sorry

/-- **[BDeS08, §9], p. 18**: `N ∂* = −∂ N`, where `N² = −1`. -/
theorem section_9_mul_diracStar {m : ℕ} {N F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hx : N x * N x = -1) :
    N x * diracStar N F x = -smoothDirac (fun y => N y * F y) x := sorry

/-- **[BDeS08, Lemma 9.1], p. 18**: `∂F = 0` iff `∂*(N F) = 0` (the printed `∂*(N f)` is a typo),
on an open set where `N² = −1`. -/
theorem lemma_9_1 {m : ℕ} {N F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hN : ∀ y ∈ U, N y * N y = -1) :
    Set.EqOn (smoothDirac F) 0 U ↔ Set.EqOn (diracStar N fun y => N y * F y) 0 U := sorry

/-- **[BDeS08, Lemma 9.2], p. 18**, in its true form: `(∂*)² F = N Δ(N F)` where `N² = −1` and
`N F` is `C²` (the printed `(∂*)² = −Δ` is `lemma_9_2_printed`). -/
theorem lemma_9_2 {m : ℕ} {N F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hN : ∀ y ∈ U, N y * N y = -1)
    (hNF : CliffordContDiffOn 2 (fun y => N y * F y) U) :
    Set.EqOn (diracStar N (diracStar N F)) (fun x => N x * smoothLaplacian (fun y => N y * F y) x)
      U := sorry

/-- **[BDeS08, Proposition 9.3 (i)], p. 19**: in `∂Ω̃ ∖ ∂Ω`, `F₁ = C[P[f]]` is left monogenic
(hence harmonic), with `F₁ = 0` in `∂Ω̃⁻`. -/
theorem proposition_9_3_i (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    SmoothMonogenicOnNhd (szegoExtensionMonogenic D hn f) (normalCollar D \ domainBoundary D) ∧
      EqOn (smoothLaplacian (szegoExtensionMonogenic D hn f)) 0
        (normalCollar D \ domainBoundary D) ∧
      EqOn (szegoExtensionMonogenic D hn f) 0 (normalCollar D ∩ domainOuter D) := sorry

/-- **[BDeS08, Proposition 9.3 (ii)], p. 19**: in `∂Ω̃ ∖ ∂Ω`, `F₂ = N C[P[ν f]]` is a null
solution of `∂*` (so `(∂*)² F₂ = 0`), with `F₂ = 0` in `∂Ω̃⁻`. -/
theorem proposition_9_3_ii (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    EqOn (diracStar (normalExtension D) (szegoExtensionNormal D hn f)) 0
        (normalCollar D \ domainBoundary D) ∧
      EqOn (diracStar (normalExtension D) (diracStar (normalExtension D)
        (szegoExtensionNormal D hn f))) 0 (normalCollar D \ domainBoundary D) ∧
      EqOn (szegoExtensionNormal D hn f) 0 (normalCollar D ∩ domainOuter D) := sorry

/-- **[BDeS08, Remark 9.4], p. 19**: the harmonic Hardy space `ℋ₂(Ω⁺)` contains `H₂(Ω⁺)`. -/
theorem remark_9_4 (D : SmoothDomain (n + 1)) : hardyDomainInner D ≤ harmonicHardyInner D := sorry

/-- **[BDeS08, Remark 9.4], p. 19**: the boundary values of `H₂(Ω⁺)` are `H₂⁺(∂Ω)`. -/
theorem remark_9_4_boundary_values (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    {h | ∃ F ∈ hardyDomainInner D, HasInnerBoundaryValue D F h} = hardyPlusBoundary D := sorry

/-- **[BDeS08, Remark 9.4], p. 19**: `H₂(Ω⁺)` is closed, through its boundary values. -/
theorem remark_9_4_closed (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) :
    IsClosed {h : HypersurfaceL2 D | ∃ F ∈ hardyDomainInner D, HasInnerBoundaryValue D F h} := sorry

/-- **[BDeS08, Remark 9.4], p. 19**: the Hardy norm `sup_{0<t≤t₀} ‖F(· − tν)‖` of `ℋ₂(Ω⁺)` is a
norm: it vanishes only for `F = 0` on `Ω⁺`. -/
theorem remark_9_4_norm (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : F ∈ harmonicHardyInner D) : hardyTraceNorm D F = 0 ↔ EqOn F 0 (domainInner D) := sorry

/-- **[BDeS08, Remark 9.4], p. 19** ("clearly `H₂(Ω⁺)` is a closed subspace of `ℋ₂(Ω⁺)`"): a limit
in the Hardy norm of functions of `H₂(Ω⁺)` that lies in `ℋ₂(Ω⁺)` lies in `H₂(Ω⁺)`. -/
theorem remark_9_4_closed_subspace (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {u : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ∀ i, u i ∈ hardyDomainInner D)
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : F ∈ harmonicHardyInner D)
    (hlim : Tendsto (fun i => hardyTraceNorm D (u i - F)) atTop (𝓝 0)) : F ∈ hardyDomainInner D := sorry

/-- **[BDeS08, §9], p. 19**: for `h ∈ H₂⁺(∂Ω)^⊥`, `ν h ∈ H₂⁺(∂Ω)`. -/
theorem section_9_normal_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {h : HypersurfaceL2 D}
    (hh : h ∈ (hardyPlusBoundary D)ᗮ) : normalMul D h ∈ hardyPlusBoundary D := sorry

/-- **[BDeS08, §9], pp. 19–20**: for `h ∈ H₂⁺(∂Ω)^⊥` and `x ∈ Ω⁺`,
`C[ν h](x) = ⟨S(ζ, x), ν(ζ) h(ζ)⟩`, `N(x) C[ν h](x) = −N(x) ⟨ν(ζ) S(ζ, x), h(ζ)⟩` and
`−N(x) C[ν h](x) = N(x) ⟨L(ζ, x), h(ζ)⟩`, `L(ζ, x) = ν(ζ) S(ζ, x)` the Garabedian kernel. -/
theorem section_9_garabedian (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1) {h : HypersurfaceL2 D}
    (hh : h ∈ (hardyPlusBoundary D)ᗮ) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceCauchyL2 D (normalMul D h) x =
        cliffordInnerL2 D (szegoKernelL2 D hn x) (normalMul D h) ∧
      normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x =
        -(normalExtension D x *
          cliffordInnerL2 D (normalMul D (szegoKernelL2 D hn x)) h) ∧
      -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x) =
        normalExtension D x * cliffordInnerL2 D (garabedianKernelL2 D hn x) h := sorry

/-- **[BDeS08, §9], p. 20**: the Garabedian kernel is reproducing for `H₂⁺(∂Ω)^⊥`: for
`h ∈ H₂⁺(∂Ω)^⊥`, `N(x) ⟨L(ζ, x), h(ζ)⟩ = −N(x) C[ν h](x)` in `Ω⁺`, a null solution of `∂*` in
`∂Ω̃⁺`, with boundary value `h`. -/
theorem section_9_garabedian_reproducing (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hardyPlusBoundary D)ᗮ) :
    EqOn (fun x => normalExtension D x * cliffordInnerL2 D (garabedianKernelL2 D hn x) h)
        (fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x))
        (domainInner D) ∧
      EqOn (diracStar (normalExtension D)
          fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x)) 0
        (normalCollar D ∩ domainInner D) ∧
      HasInnerBoundaryValue D
        (fun x => normalExtension D x * cliffordInnerL2 D (garabedianKernelL2 D hn x) h) h := sorry

/-- **[BDeS08, §9], p. 20**: `L(·, x) ∈ H₂⁺(∂Ω)^⊥`. -/
theorem section_9_garabedian_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) : garabedianKernelL2 D hn x ∈ (hardyPlusBoundary D)ᗮ := sorry

/-- **[BDeS08, §9], p. 20**: `L(ζ, x) = ν(ζ) P[C(ζ, x)] = P^⊥[ν(ζ) C(ζ, x)]`. -/
theorem section_9_garabedian_Pperp (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (x : EuclideanPoint (n + 1)) :
    garabedianKernelL2 D hn x =
      (hypersurfaceHilbertData D hn).Pperp (normalMul D (cauchyKernelL2 D x)) := sorry

/-- **[BDeS08, §9], p. 20**: `L(ζ, x) = P^⊥[E(x − ζ)]`. -/
theorem section_9_garabedian_fundamental (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    garabedianKernelL2 D hn x = (hypersurfaceHilbertData D hn).Pperp
      (boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (x - 𝔢 ζ))) := sorry

/-- **[BDeS08, §9], p. 20**: `E(x − ζ) = ν(ζ) C(ζ, x)`. -/
theorem section_9_normal_cauchy_kernel (D : SmoothDomain (n + 1)) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) :
    normalMul D (cauchyKernelL2 D x) =
      boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (x - 𝔢 ζ)) := sorry

/-- **[BDeS08, §9], p. 20**: for `x ∈ Ω⁺`, `E(x − ζ) ∈ H₂⁻(∂Ω)`. -/
theorem section_9_fundamental_mem (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (x - 𝔢 ζ)) ∈ hardyMinusBoundary D := sorry

/-! ## Errata: the printed forms that fail -/

/-- **[BDeS08, §5], p. 9**, as printed: "`C[ζ/|ζ|ᵐ](x) = x/|x|ᵐ` for `x ∈ Ω⁻`" fails (for the
tacit `0 ∈ Ω⁺`); it is `−x/|x|ᵐ` (`section_5_example_position_outer`). -/
theorem section_5_example_position_outer_printed (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainInner D) :
    ¬∀ x ∈ domainOuter D, hypersurfaceCauchy D (fun ζ => positionKernel (𝔢 ζ)) x =
      positionKernel x := sorry

/-- **[BDeS08, §5], p. 9**, as printed without the tacit `0 ∈ Ω⁺`: for `0 ∈ Ω⁻`,
"`H[ζ/|ζ|ᵐ] = −ζ/|ζ|ᵐ`" fails at every boundary point; there `ζ/|ζ|ᵐ ∈ H₂⁺(∂Ω)`
(`section_5_example_position_hilbert_outer`). -/
theorem section_5_example_position_hilbert_printed (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    (h0 : (0 : EuclideanPoint (n + 1)) ∈ domainOuter D) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    hypersurfaceHilbert D (fun ζ => positionKernel (𝔢 ζ)) ξ ≠ -positionKernel (𝔢 ξ) := sorry

/-- **[BDeS08, Proposition 6.1], p. 10**, as printed: `S(ζ, x) = P[(1/a_m) ν(ζ)(ζ − x)/|ζ − x|ᵐ]`
fails for `x ∈ Ω⁺`: the printed kernel `szegoPrintedFun` is `−C(ζ, x)`, and its projection is
`−S(ζ, x) ≠ S(ζ, x)`. -/
theorem proposition_6_1_printed (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    (hypersurfaceHilbertData D hn).P (boundaryL2 D (szegoPrintedFun D x)) = -szegoKernelL2 D hn x ∧
      (hypersurfaceHilbertData D hn).P (boundaryL2 D (szegoPrintedFun D x)) ≠
        szegoKernelL2 D hn x := sorry

/-- **[BDeS08, proof of Proposition 6.3], p. 11**, as printed: "`S̄ S = |S|²` since `S` is
parabivector valued" fails for `m ≥ 4`: in `ℝ_{0,4}`, `a = e₁e₂ + e₃e₄` has `ā a = 2 − 2e₁e₂e₃e₄`
(`proposition_6_3_simple` is the case of a simple bivector). -/
theorem proposition_6_3_printed :
    ¬ ∀ a ∈ euclideanGrade 4 0 ⊔ euclideanGrade 4 2,
      ∃ r : ℝ, cliffordConj a * a = algebraMap ℝ (EuclideanCliffordAlgebra 4) r := sorry

/-- **[BDeS08, Lemma 9.2], p. 18**, as printed: "`(∂*)² = −Δ`" fails for `m ≥ 2`: for
`N = x/|x|` on `ℝᵐ ∖ {0}` and `F = 1`, `(∂*)² 1 = (m − 1)/|x|² ≠ 0 = −Δ 1` (`lemma_9_2`). -/
theorem lemma_9_2_printed {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 →
      diracStar (radialUnitField m) (diracStar (radialUnitField m) fun _ => 1) x =
        -smoothLaplacian (fun _ => (1 : EuclideanCliffordAlgebra m)) x := sorry

/-- **[BDeS08, Proposition 9.3 (iii)], p. 19**, as printed: "`F = F₁ − F₂` is harmonic in
`∂Ω̃ ∖ ∂Ω`" fails: for the unit ball and `f = −ν`, `F = −x/|x|` in `∂Ω̃⁺`, nowhere harmonic (the
proof's `ΔF₂ = (∂*)² F₂` rests on Lemma 9.2 as printed). -/
theorem proposition_9_3_iii_printed (hn : 2 ≤ n + 1) :
    ¬ ∀ (D : SmoothDomain (n + 1)) (f : HypersurfaceL2 D),
      EqOn (smoothLaplacian (szegoExtension D hn f)) 0 (normalCollar D \ domainBoundary D) := sorry

end CliffordAnalysis.Comparator.BDeS08
