/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.MatrixCauchyMonogenic
public import CliffordAnalysis.Distribution.HermitianFundamentalSolution

/-!
# The comparator challenge: [BDKDeS08]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2008MatrixHilbertTransform.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

open scoped TensorProduct Distributions

namespace CliffordAnalysis.Comparator.BDKDeS08

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-! ## §2: Hermitean Clifford analysis ([BDKDeS08, §2], pp. 3–5) -/

/-- **[BDKDeS08, §2], p. 4**: the complex structure `J[eⱼ] = −e_{n+j}`, `J[e_{n+j}] = eⱼ`, extended
to `ℝ_{0,2n}` (`𝒥`), is the conjugation by the spin element `s_J`. -/
theorem section_2_complex_structure (a : ℛ) : spinAd (sJSpin n) a = cliffordJ (n + 1) a := sorry

/-- **[BDKDeS08, §2], p. 5**: `g` is h-monogenic, `∂_X g = 0 = ∂_{X|} g`, iff
`∂_Z g = 0 = ∂_{Z†} g`. -/
theorem section_2_hMonogenic (g : 𝔼 → 𝔸) (x : 𝔼) :
    (cDirac g x = 0 ∧ cDiracJ g x = 0) ↔ (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) := sorry

/-! ## §3: the Cauchy integrals and Hilbert transforms ([BDKDeS08, §3], pp. 6–8) -/

/-- **[BDKDeS08, §3], p. 6**: the fundamental solution of `∂_{X|}` is `E| = 𝒥[E]`
(`E|(X) = X̄|/(a_{2n}|X|^{2n})`). -/
theorem section_3_twisted_kernel (x : 𝔼) :
    rotFundamentalSolution (sJSpin n) x = cliffordJ (n + 1) (fundamentalSolution _ x) := sorry

/-- **[BDKDeS08, (3.1)], p. 6**: `E(X) → 0` and `E|(X) → 0` as `|X| → ∞`. -/
theorem equation_3_1 :
    Tendsto (cliffordCoordinates (fundamentalSolution (n + 1 + n + 1))) (cocompact _) (𝓝 0) ∧
      Tendsto (cliffordCoordinates (rotFundamentalSolution (sJSpin n))) (cocompact _) (𝓝 0) := sorry

/-- **[BDKDeS08, §3], p. 6**: the associated Cauchy integral
`C|[g](Y) = ∫_{∂Γ} E|(X − Y) dσ_{X|} g(X)` is `𝒥 C[𝒥⁻¹g]`. -/
theorem section_3_associated_cauchy (D : SmoothDomain (n + 1 + n + 1))
    (u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ) (Y : 𝔼) :
    rotCauchy D (sJSpin n) u Y =
      spinAd (sJSpin n) (hypersurfaceCauchy D (fun ζ => spinAd (star (sJSpin n)) (u ζ)) Y) := sorry

/-- **[BDKDeS08, (3.2)], p. 7**: `C⁺[g] = ½g + ½H[g]` (Lipschitz densities). -/
theorem equation_3_2_inner (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := sorry

/-- **[BDKDeS08, (3.2)], p. 7**: `C⁻[g] = −½g + ½H[g]`. -/
theorem equation_3_2_outer (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (𝔈 (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := sorry

/-- **[BDKDeS08, (3.3)], p. 7**: `C|⁺[g] = ½g + ½H|[g]`. -/
theorem equation_3_3_inner (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (rotCauchy D (sJSpin n) u)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • rotHilbert D (sJSpin n) u ξ))) := sorry

/-- **[BDKDeS08, (3.3)], p. 7**: `C|⁻[g] = −½g + ½H|[g]`. -/
theorem equation_3_3_outer (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (rotCauchy D (sJSpin n) u)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (𝔈 (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • rotHilbert D (sJSpin n) u ξ))) := sorry

/-- **[BDKDeS08, §3], p. 7**: `H|[g](U) = 2 lim_{ε→0+} ∫_{∂Γ∖B(U,ε)} E|(X − U) dσ_{X|} g(X)`. -/
theorem section_3_twisted_pv (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • 𝔈 (rotCauchyTrunc D (sJSpin n) u ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 (rotHilbert D (sJSpin n) u ξ))) := sorry

/-- **[BDKDeS08, §3], p. 7**: on `L²(∂Γ)`, `H|` is the principal value on Lipschitz densities. -/
theorem section_3_twisted_extension (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary) :
    (rotHilbertData D (sJSpin n) two_le_dim).H (boundaryL2 D u) =
      boundaryL2 D (rotHilbert D (sJSpin n) u) := sorry

/-- **[BDKDeS08, Proposition 3.1 P(1)], p. 7**: `H` and `H|` are bounded linear operators on
`L²(∂Γ)`. -/
theorem proposition_3_1_P1 (D : SmoothDomain (n + 1 + n + 1)) :
    (∀ f, ‖(hypersurfaceHilbertData D two_le_dim).H f‖ ≤
      ‖(hypersurfaceHilbertData D two_le_dim).H‖ * ‖f‖) ∧
    ∀ f, ‖(rotHilbertData D (sJSpin n) two_le_dim).H f‖ ≤
      ‖(rotHilbertData D (sJSpin n) two_le_dim).H‖ * ‖f‖ := sorry

/-- **[BDKDeS08, Proposition 3.1 P(2)], p. 7**: `H² = H|² = 1`. -/
theorem proposition_3_1_P2 (D : SmoothDomain (n + 1 + n + 1)) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D two_le_dim).H ((hypersurfaceHilbertData D two_le_dim).H f) = f ∧
      (rotHilbertData D (sJSpin n) two_le_dim).H
        ((rotHilbertData D (sJSpin n) two_le_dim).H f) = f := sorry

/-- **[BDKDeS08, Proposition 3.1 P(3)], p. 7**: `H* = νHν` and `H|* = ν|H|ν|`, `ν|` the
multiplication by `𝒥[ν]`. -/
theorem proposition_3_1_P3 (D : SmoothDomain (n + 1 + n + 1)) :
    ContinuousLinearMap.adjoint (hypersurfaceHilbertData D two_le_dim).H =
        normalMul D ∘L (hypersurfaceHilbertData D two_le_dim).H ∘L normalMul D ∧
      ContinuousLinearMap.adjoint (rotHilbertData D (sJSpin n) two_le_dim).H =
        (rotHilbertData D (sJSpin n) two_le_dim).ν ∘L (rotHilbertData D (sJSpin n) two_le_dim).H ∘L
          (rotHilbertData D (sJSpin n) two_le_dim).ν := sorry

/-- **[BDKDeS08, §3], p. 7**: `ν|` is the multiplication by `ν| = 𝒥[ν]`. -/
theorem section_3_twisted_normal (D : SmoothDomain (n + 1 + n + 1)) (f : HypersurfaceL2 D) :
    ((rotHilbertData D (sJSpin n) two_le_dim).ν f =ᵐ[D.surfaceMeasure]
      fun ζ => cliffordEuclideanCoord (n + 1 + n + 1) (rotNormal D (sJSpin n) ζ *
        (cliffordEuclideanCoord (n + 1 + n + 1)).symm (f ζ))) ∧
      ∀ ζ, rotNormal D (sJSpin n) ζ = cliffordJ (n + 1) (cliffordNormal D ζ) := sorry

/-- **[BDKDeS08, Proposition 3.1 P(4)], p. 7**: `H[g] = g` iff `g ∈ H²(∂Γ)`. -/
theorem proposition_3_1_P4 (D : SmoothDomain (n + 1 + n + 1)) {g : HypersurfaceL2 D} :
    g ∈ hardyPlusBoundary D ↔ (hypersurfaceHilbertData D two_le_dim).H g = g := sorry

/-- **[BDKDeS08, Proposition 3.1 P(4)], p. 7**: `H|[g] = g` iff `g ∈ H|²(∂Γ)`, the closure of the
boundary values of the `∂_{X|}`-monogenic functions with `L²` boundary values. -/
theorem proposition_3_1_P4_twisted (D : SmoothDomain (n + 1 + n + 1)) {g : HypersurfaceL2 D} :
    g ∈ closure {h | ∃ F ∈ rotHardyDomainInner D (sJSpin n), HasInnerBoundaryValue D F h} ↔
      (rotHilbertData D (sJSpin n) two_le_dim).H g = g := sorry

/-- **[BDKDeS08, §3], pp. 7–8**: `H²(Γ⁺)` and `H²(∂Γ)` correspond: for `g ∈ H²(∂Γ)` the Cauchy
integral `C[g]` has the boundary value `g`. -/
theorem section_3_hardy_extension (D : SmoothDomain (n + 1 + n + 1)) {g : HypersurfaceL2 D}
    (hg : g ∈ hardyPlusBoundary D) : HasInnerBoundaryValue D (hypersurfaceCauchyL2 D g) g := sorry

/-! ## §4: the Hermitean Cauchy integral ([BDKDeS08, §4], pp. 8–11) -/

/-- **[BDKDeS08, §4], p. 8**: the Hermitean Cauchy kernels `𝓔 = −(E + iE|)` and
`𝓔† = E − iE|`. -/
theorem section_4_kernels (x : 𝔼) :
    hermKernel x = -((1 : ℂ) ⊗ₜ fundamentalSolution _ x +
        Complex.I • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) x)) ∧
      hermKernelDagger x = (1 : ℂ) ⊗ₜ fundamentalSolution _ x -
        Complex.I • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) x) := sorry

/-- **[BDKDeS08, (4.1)], p. 8**: `𝓔(Z) → 0` and `𝓔†(Z) → 0` as `|Z| → ∞`. -/
theorem equation_4_1 :
    Tendsto (cliffordCoordinates (reF (hermKernel (n := n)))) (cocompact _) (𝓝 0) ∧
      Tendsto (cliffordCoordinates (imF (hermKernel (n := n)))) (cocompact _) (𝓝 0) ∧
      Tendsto (cliffordCoordinates (reF (hermKernelDagger (n := n)))) (cocompact _) (𝓝 0) ∧
      Tendsto (cliffordCoordinates (imF (hermKernelDagger (n := n)))) (cocompact _) (𝓝 0) := sorry

/-- **[BDKDeS08, Definition 4.1], p. 9**: `G₁₂` is H-monogenic iff `D_{(Z,Z†)} G₁₂ = O`, i.e.
`∂_Z[g₁] + ∂_{Z†}[g₂] = 0` and `∂_{Z†}[g₁] + ∂_Z[g₂] = 0`. -/
theorem definition_4_1 (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 := sorry

/-- **[BDKDeS08, §4], p. 9**: `G₀ = [[g, 0], [0, g]]` is H-monogenic iff `g` is h-monogenic. -/
theorem section_4_diagonal {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    IsHMonogenicAt g 0 x ↔ cDirac g x = 0 ∧ cDiracJ g x = 0 := sorry

/-- **[BDKDeS08, §4], p. 11**: `D_{(Z,Z†)} G₁₂ = O` iff `∂_X[g₁ − g₂] = 0` and
`∂_{X|}[g₁ + g₂] = 0`. -/
theorem section_4_system {g₁ g₂ : 𝔼 → 𝔸} {x : 𝔼} (h₁ : PartsDifferentiableAt g₁ x)
    (h₂ : PartsDifferentiableAt g₂ x) :
    IsHMonogenicAt g₁ g₂ x ↔ cDirac (g₁ - g₂) x = 0 ∧ cDiracJ (g₁ + g₂) x = 0 := sorry

/-- **[BDKDeS08, §4], p. 10**: the Hermitean surface elements
`dσ_Z = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_X − i dσ_{X|})`, `dσ_{Z†} = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_X + i dσ_{X|})`. -/
theorem section_4_surface (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurface D ζ = (-(1 / 4 : ℂ) * hermConst n) • ((1 : ℂ) ⊗ₜ cliffordNormal D ζ -
        Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (cliffordNormal D ζ))) ∧
      hermSurfaceDagger D ζ = (-(1 / 4 : ℂ) * hermConst n) • ((1 : ℂ) ⊗ₜ cliffordNormal D ζ +
        Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (cliffordNormal D ζ))) := sorry

/-- **[BDKDeS08, Theorem 4.1], p. 10**: for `G₁₂` H-monogenic,
`∫_{∂Γ} 𝓔(Z − V) dΣ G₁₂(X) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` for `Y ∈ Γ⁺`. -/
theorem theorem_4_1_inner (D : SmoothDomain (n + 1 + n + 1)) {g₁ g₂ : 𝔼 → 𝔸} {U : Set 𝔼}
    (h : HMonogenicData (D := D) g₁ g₂ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    matrixCauchyL2 D (hermBoundaryMat D g₁ g₂) Y = (hermConst n • g₁ Y, hermConst n • g₂ Y) := sorry

/-- **[BDKDeS08, Theorem 4.1], p. 10**: the integral is `O` for `Y ∈ Γ⁻`. -/
theorem theorem_4_1_outer (D : SmoothDomain (n + 1 + n + 1)) {g₁ g₂ : 𝔼 → 𝔸} {U : Set 𝔼}
    (h : HMonogenicData (D := D) g₁ g₂ U) {Y : 𝔼} (hY : Y ∈ domainOuter D) :
    matrixCauchyL2 D (hermBoundaryMat D g₁ g₂) Y = 0 := sorry

/-- **[BDKDeS08, Corollary 4.1], p. 10**: for `g` h-monogenic,
`∫_{∂Γ} 𝓔(Z − V) dΣ G₀(X) = (−1)^{n(n+1)/2}(2i)ⁿ G₀(Y)` in `Γ⁺`. -/
theorem corollary_4_1_inner (D : SmoothDomain (n + 1 + n + 1)) {g : 𝔼 → 𝔸} {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) (hre : CliffordContDiffOn 1 (reF g) U)
    (him : CliffordContDiffOn 1 (imF g) U) (hg : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0)
    {Y : 𝔼} (hY : Y ∈ domainInner D) :
    matrixCauchyL2 D (hermBoundaryMat D g 0) Y = (hermConst n • g Y, hermConst n • (0 : 𝔸)) := sorry

/-- **[BDKDeS08, Corollary 4.1], p. 10**: the integral is `O` in `Γ⁻`. -/
theorem corollary_4_1_outer (D : SmoothDomain (n + 1 + n + 1)) {g : 𝔼 → 𝔸} {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) (hre : CliffordContDiffOn 1 (reF g) U)
    (him : CliffordContDiffOn 1 (imF g) U) (hg : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0)
    {Y : 𝔼} (hY : Y ∈ domainOuter D) : matrixCauchyL2 D (hermBoundaryMat D g 0) Y = 0 := sorry

/-- **[BDKDeS08, (4.4)], p. 11**: `C[G₁₂] = ½(−1)^{n(n+1)/2}(2i)ⁿ
[[C[g₁ − g₂] + C|[g₁ + g₂], −C[g₁ − g₂] + C|[g₁ + g₂]], [·, ·]]`. -/
theorem equation_4_4 (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    matrixCauchyL2 D G Y =
      ((hermConst n / 2) • (cCauchyL2 ((pairOf G).1 - (pairOf G).2) Y +
          cTwistedCauchyL2 ((pairOf G).1 + (pairOf G).2) Y),
        (hermConst n / 2) • (-cCauchyL2 ((pairOf G).1 - (pairOf G).2) Y +
          cTwistedCauchyL2 ((pairOf G).1 + (pairOf G).2) Y)) := sorry

/-- **[BDKDeS08, (4.5)], p. 11**: `C[G₀] = ½(−1)^{n(n+1)/2}(2i)ⁿ
[[C[g] + C|[g], −C[g] + C|[g]], [·, ·]]`. -/
theorem equation_4_5 (D : SmoothDomain (n + 1 + n + 1)) (g : HermL2 D) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    matrixCauchyL2 D (WithLp.toLp 2 (g, 0)) Y =
      ((hermConst n / 2) • (cCauchyL2 g Y + cTwistedCauchyL2 g Y),
        (hermConst n / 2) • (-cCauchyL2 g Y + cTwistedCauchyL2 g Y)) := sorry

/-! ### The complements of §4: kernels, forms, H-monogenicity -/

/-- **[BDKDeS08, §4], p. 8**: `𝓔(Z) = 2Z/(a_{2n}|Z|^{2n})` and `𝓔†(Z) = 2Z†/(a_{2n}|Z|^{2n})`, with
`Z = ½(X + iX|)`, `Z† = −½(X − iX|)` and `|Z| = |X|`. -/
theorem section_4_kernel_closed_form (x : 𝔼) :
    hermKernel x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
        euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZ x ∧
      hermKernelDagger x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
        euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZDagger x := sorry

/-- **[BDKDeS08, §4], p. 9**: `D_{(Z,Z†)} 𝓔 = δ`: `∂_Z 𝓔 + ∂_{Z†} 𝓔† = δ` and
`∂_{Z†} 𝓔 + ∂_Z 𝓔† = 0`, the circulant matrix `𝓔` being a fundamental solution of
`D_{(Z,Z†)}`. -/
theorem section_4_fundamental_solution :
    hDiracZD (n + 1) (hermKernelD (n + 1)) + hDiracZDaggerD (n + 1) (hermKernelDaggerD (n + 1)) =
        deltaD _ ∧
      hDiracZDaggerD (n + 1) (hermKernelD (n + 1)) + hDiracZD (n + 1) (hermKernelDaggerD (n + 1)) =
        0 := sorry

/-- **[BDKDeS08, §4], pp. 8–9**: the distribution `𝓔 = −(E + iE|)` is the function
`2Z/(a_{2n}|Z|^{2n})`: `⟨𝓔, φ⟩ = Σⱼ (∫ yⱼ φ(y)/(a_{2n}|y|^{2n}) dy)(eⱼ + i𝒥[eⱼ])`. -/
theorem section_4_kernel_distribution (φ : 𝓓(euclideanOpens (n + 1 + (n + 1)), ℝ)) :
    hermKernelD (n + 1) φ = ∑ j, ((∫ y, (1 / sphereArea (n + 1 + (n + 1))) *
      (y j / euclideanNorm y ^ (n + 1 + (n + 1))) * φ y : ℝ) : ℂ) •
        (cliffordE j + Complex.I • cliffordJD (n + 1) (cliffordE j)) := sorry

/-- **[BDKDeS08, §4], p. 9**: `𝓔` is H-monogenic in `ℝ^{2n} ∖ {0}`. -/
theorem section_4_kernel_hMonogenic {x : 𝔼} (hx : x ≠ 0) :
    IsHMonogenicAt hermKernel hermKernelDagger x := sorry

/-- **[BDKDeS08, §4], p. 10**: `dσ_Z = Σⱼ 𝔣ⱼ† dẑⱼ` and `dσ_{Z†} = Σⱼ 𝔣ⱼ dẑⱼᶜ`, with
`dẑⱼ = (dz₁ ∧ dz₁ᶜ) ∧ ⋯ ∧ ([dzⱼ] ∧ dzⱼᶜ) ∧ ⋯ ∧ (dzₙ ∧ dzₙᶜ)`. -/
theorem section_4_surface_forms :
    surfZ (N := n + 1) = ∑ j, lmulF (hermWittDagger j) (dzHat j) ∧
      surfZDagger (N := n + 1) = ∑ j, lmulF (hermWitt j) (dzcHat j) := sorry

/-- **[BDKDeS08, §4], p. 10**: the surface elements of the Cauchy integral are these forms on `∂Γ`. -/
theorem section_4_surface_forms_boundary (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurface D ζ = evalNormal (surfZ (N := n + 1)) (𝔢 (D.normal ζ)) ∧
      hermSurfaceDagger D ζ = evalNormal (surfZDagger (N := n + 1)) (𝔢 (D.normal ζ)) := sorry

/-- **[BDKDeS08, §4], p. 11**: `C[G₁₂]` is H-monogenic in `Γ^±`, `D_{(V,V†)} C[G₁₂] = O`. -/
theorem section_4_cauchy_hMonogenic {D : SmoothDomain (n + 1 + n + 1)} (G : HermMatL2 D) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    IsHMonogenicAt (fun Y => (matrixCauchyL2 D G Y).1) (fun Y => (matrixCauchyL2 D G Y).2) Y := sorry

/-- **[BDKDeS08, §4], p. 11**: `C[G₀]` is H-monogenic in `Γ^±`. -/
theorem section_4_cauchy_diagonal_hMonogenic {D : SmoothDomain (n + 1 + n + 1)} (g : HermL2 D)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsHMonogenicAt (fun Y => (matrixCauchyL2 D (WithLp.toLp 2 (g, 0)) Y).1)
      (fun Y => (matrixCauchyL2 D (WithLp.toLp 2 (g, 0)) Y).2) Y := sorry

/-- **[BDKDeS08, §4], p. 8**: if `H[g] = H|[g]`, then `C[g] = C|[g]` in `Γ^±` (Lipschitz `g`). -/
theorem section_4_hilbert_eq (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hH : ∀ ξ ∈ D.boundary, hypersurfaceHilbert D u ξ = rotHilbert D (sJSpin n) u ξ) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) : hypersurfaceCauchy D u Y = rotCauchy D (sJSpin n) u Y := sorry

/-- **[BDKDeS08, §4], p. 8**: in that case `C[g]` is the h-monogenic Cauchy integral in `Γ^±`. -/
theorem section_4_hilbert_eq_hMonogenic (D : SmoothDomain (n + 1 + n + 1)) {L : NNReal}
    {u : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    (hu : LipschitzOnWith L (fun ζ => 𝔈 (u ζ)) D.boundary)
    (hH : ∀ ξ ∈ D.boundary, hypersurfaceHilbert D u ξ = rotHilbert D (sJSpin n) u ξ) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    smoothDirac (hypersurfaceCauchy D u) Y = 0 ∧
      rotDirac (sJSpin n) (hypersurfaceCauchy D u) Y = 0 := sorry

/-- **[BDKDeS08, §4], p. 9**: for scalar (complex-valued) `g`, `[[g, g†], [g†, g]]` is
H-monogenic iff `g` is h-monogenic. -/
theorem section_4_dagger_scalar {g : 𝔼 → 𝔸} {c : 𝔼 → ℂ} (hc : ∀ y, g y = c y • (1 : 𝔸))
    (x : 𝔼) :
    IsHMonogenicAt g (fun y => complexCliffordConj _ (g y)) x ↔
      cDirac g x = 0 ∧ cDiracJ g x = 0 := sorry

/-- **[BDKDeS08, §4], p. 9**: h-monogenicity of `g` does not imply H-monogenicity of
`[[g, g†], [g†, g]]`: `g = x₁ − y₁e₁e_{n+1}`. -/
theorem section_4_dagger_not_H (x : 𝔼) :
    (cDirac (daggerExampleH n) x = 0 ∧ cDiracJ (daggerExampleH n) x = 0) ∧
      ¬IsHMonogenicAt (daggerExampleH n) (fun y => complexCliffordConj _ (daggerExampleH n y)) x := sorry

/-- **[BDKDeS08, §4], p. 9**: H-monogenicity of `[[g, g†], [g†, g]]` does not imply
h-monogenicity of `g`: `g = i(x₁e_{n+1} − x₂e_{n+2})`, the paper's `n ≥ 2`. -/
theorem section_4_dagger_not_h (hn : 1 ≤ n) (x : 𝔼) :
    IsHMonogenicAt (daggerExampleHH n) (fun y => complexCliffordConj _ (daggerExampleHH n y)) x ∧
      cDirac (daggerExampleHH n) x ≠ 0 := sorry

/-! ## §5: the matrix Hilbert transform ([BDKDeS08, §5], pp. 11–16) -/

/-- **[BDKDeS08, §5], p. 11**: `𝐇 = ½[[H + H|, −H + H|], [−H + H|, H + H|]]`, acting by matrix
multiplication. -/
theorem section_5_hilbert (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    pairOf ((matrixHilbertData D).H G) =
      ((1 / 2 : ℝ) • (((hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).1 +
          (-(hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).2),
        (1 / 2 : ℝ) • ((-(hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).1 +
          ((hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).2)) := sorry

/-- **[BDKDeS08, Proposition 5.1], p. 12**: `C⁺[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ(½G₁₂ + ½𝐇[G₁₂])`. -/
theorem proposition_5_1_inner (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).1)
        (hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).1 + (pairOf ((matrixHilbertData D).H G)).1))) ∧
      HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).2)
        (hsmul (hermConst n) ((1 / 2 : ℝ) • ((pairOf G).2 + (pairOf ((matrixHilbertData D).H G)).2))) := sorry

/-- **[BDKDeS08, Proposition 5.1], p. 12**: `C⁻[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ(−½G₁₂ + ½𝐇[G₁₂])`. -/
theorem proposition_5_1_outer (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    (HasOuterBoundaryValue D (reF fun Y => (matrixCauchyL2 D G Y).1)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).1 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).1))).1 ∧
      HasOuterBoundaryValue D (imF fun Y => (matrixCauchyL2 D G Y).1)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).1 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).1))).2) ∧
    (HasOuterBoundaryValue D (reF fun Y => (matrixCauchyL2 D G Y).2)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).2 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).2))).1 ∧
      HasOuterBoundaryValue D (imF fun Y => (matrixCauchyL2 D G Y).2)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • (pairOf G).2 +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H G)).2))).2) := sorry

/-- **[BDKDeS08, Corollary 5.1], p. 12**: `C⁺[G₀] = (−1)^{n(n+1)/2}(2i)ⁿ(½G₀ + ½𝐇[G₀])`. -/
theorem corollary_5_1_inner (D : SmoothDomain (n + 1 + n + 1)) (g : HermL2 D) :
    HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D (WithLp.toLp 2 (g, 0)) Y).1)
        (hsmul (hermConst n) ((1 / 2 : ℝ) • (g +
          (pairOf ((matrixHilbertData D).H (WithLp.toLp 2 (g, 0)))).1))) ∧
      HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D (WithLp.toLp 2 (g, 0)) Y).2)
        (hsmul (hermConst n) ((1 / 2 : ℝ) • (0 +
          (pairOf ((matrixHilbertData D).H (WithLp.toLp 2 (g, 0)))).2))) := sorry

/-- **[BDKDeS08, Corollary 5.1], p. 12**: `C⁻[G₀] = (−1)^{n(n+1)/2}(2i)ⁿ(−½G₀ + ½𝐇[G₀])`
(the first entry; the second is the same with `0` for `g`). -/
theorem corollary_5_1_outer (D : SmoothDomain (n + 1 + n + 1)) (g : HermL2 D) :
    HasOuterBoundaryValue D (reF fun Y => (matrixCauchyL2 D (WithLp.toLp 2 (g, 0)) Y).1)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • g +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H (WithLp.toLp 2 (g, 0)))).1))).1 ∧
      HasOuterBoundaryValue D (imF fun Y => (matrixCauchyL2 D (WithLp.toLp 2 (g, 0)) Y).1)
        (pairOf (hsmul (hermConst n) ((-(1 / 2) : ℝ) • g +
          (1 / 2 : ℝ) • (pairOf ((matrixHilbertData D).H (WithLp.toLp 2 (g, 0)))).1))).2 := sorry

/-- **[BDKDeS08, Lemma 5.1 (i)], p. 13**: `⟨F, λG + K⟩ = λ⟨F, G⟩ + ⟨F, K⟩`. -/
theorem lemma_5_1_i {D : SmoothDomain (n + 1 + n + 1)} (c : ℂ) (F G K : HermMatL2 D) :
    matInner F (msmul c G + K) = c • matInner F G + matInner F K := sorry

/-- **[BDKDeS08, Lemma 5.1 (ii)], p. 13**: if `⟨F, G⟩ = O` for all `F`, then `G = O`. -/
theorem lemma_5_1_ii {D : SmoothDomain (n + 1 + n + 1)} {G : HermMatL2 D}
    (h : ∀ F, matInner F G = 0) : G = 0 := sorry

/-- **[BDKDeS08, Lemma 5.1 (iii)], p. 13**: `⟨F, G⟩† = ⟨G, F⟩`. -/
theorem lemma_5_1_iii {D : SmoothDomain (n + 1 + n + 1)} (F G : HermMatL2 D) :
    Prod.map (complexCliffordConj _) (complexCliffordConj _) (matInner F G) = matInner G F := sorry

/-- **[BDKDeS08, §5], p. 13**: the matrical normal `𝐕` satisfies `𝐕² = −𝐈`. -/
theorem section_5_normal_sq (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    (matrixHilbertData D).ν ((matrixHilbertData D).ν G) = -G := sorry

/-- **[BDKDeS08, Theorem 5.1 P(1)], p. 13**: `𝐇` is a bounded (complex-)linear operator on
`𝐋²(∂Γ)`. -/
theorem theorem_5_1_P1 (D : SmoothDomain (n + 1 + n + 1)) :
    (∀ G, ‖(matrixHilbertData D).H G‖ ≤ ‖(matrixHilbertData D).H‖ * ‖G‖) ∧
      ∀ c G, (matrixHilbertData D).H (msmul c G) = msmul c ((matrixHilbertData D).H G) := sorry

/-- **[BDKDeS08, Theorem 5.1 P(2)], p. 13**: `𝐇² = 𝐈`. -/
theorem theorem_5_1_P2 (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    (matrixHilbertData D).H ((matrixHilbertData D).H G) = G := sorry

/-- **[BDKDeS08, Theorem 5.1 P(3)], p. 13**: `𝐇* = 𝐕𝐇𝐕`, for the real inner product. -/
theorem theorem_5_1_P3 (D : SmoothDomain (n + 1 + n + 1)) :
    ContinuousLinearMap.adjoint (matrixHilbertData D).H =
      (matrixHilbertData D).ν ∘L (matrixHilbertData D).H ∘L (matrixHilbertData D).ν := sorry

/-- **[BDKDeS08, Theorem 5.1 P(3)], p. 13**: `⟨𝐇F, G⟩_{𝐋²} = ⟨F, 𝐕𝐇𝐕G⟩_{𝐋²}`. -/
theorem theorem_5_1_P3_matrix {D : SmoothDomain (n + 1 + n + 1)} (F G : HermMatL2 D) :
    matInner ((matrixHilbertData D).H F) G =
      matInner F ((matrixHilbertData D).ν ((matrixHilbertData D).H ((matrixHilbertData D).ν G))) := sorry

/-- **[BDKDeS08, Theorem 5.1 P(4)], p. 13**: `𝐇[G₁₂] = G₁₂` iff `G₁₂ ∈ H²(∂Γ)`. -/
theorem theorem_5_1_P4 {D : SmoothDomain (n + 1 + n + 1)} {G : HermMatL2 D} :
    G ∈ matrixHardyBoundary D ↔ (matrixHilbertData D).H G = G := sorry

/-- **[BDKDeS08, (5.2)], p. 15**: `𝐇[G₁₂] = G₁₂` iff `H[g₁ − g₂] = g₁ − g₂` and
`H|[g₁ + g₂] = g₁ + g₂`. -/
theorem equation_5_2 {D : SmoothDomain (n + 1 + n + 1)} {G : HermMatL2 D} :
    (matrixHilbertData D).H G = G ↔
      (hermHilbertData D).H ((pairOf G).1 - (pairOf G).2) = (pairOf G).1 - (pairOf G).2 ∧
        (hermTwistedHilbertData D).H ((pairOf G).1 + (pairOf G).2) = (pairOf G).1 + (pairOf G).2 := sorry

/-- **[BDKDeS08, (5.3)–(5.4)], p. 16**: `G₁₂ ⊥ H²(∂Γ)` iff `𝐇*[G₁₂] = −G₁₂`. -/
theorem equation_5_4 {D : SmoothDomain (n + 1 + n + 1)} {G : HermMatL2 D} :
    G ∈ (matrixHilbertData D).hardyPlusᗮ ↔ (matrixHilbertData D).Hstar G = -G := sorry

/-- **[BDKDeS08, Proposition 5.2], p. 15**: `𝐋²(∂Γ) = H²(∂Γ) ⊕⊥ 𝐕H²(∂Γ)`: complementary and
orthogonal. -/
theorem proposition_5_2 (D : SmoothDomain (n + 1 + n + 1)) :
    IsCompl (matrixHilbertData D).hardyPlus
        ((matrixHilbertData D).hardyPlus.map ((matrixHilbertData D).ν : HermMatL2 D →ₗ[ℝ] _)) ∧
      (matrixHilbertData D).hardyPlus ⟂
        (matrixHilbertData D).hardyPlus.map ((matrixHilbertData D).ν : HermMatL2 D →ₗ[ℝ] _) := sorry

/-- **[BDKDeS08, Proposition 5.2], p. 16**: `H²(∂Γ)` is the `+1` eigenspace of `𝐇`. -/
theorem proposition_5_2_hardy (D : SmoothDomain (n + 1 + n + 1)) :
    matrixHardyBoundary D = ((matrixHilbertData D).hardyPlus : Set (HermMatL2 D)) := sorry

end CliffordAnalysis.Comparator.BDKDeS08
