/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.MartinelliBochner
public import CliffordAnalysis.Distribution.HermitianFundamentalSolution

/-!
# The comparator challenge: [BDKDeSPS09]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2009CauchyMartinelliBochner.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

open scoped TensorProduct Distributions

open Classical

namespace CliffordAnalysis.Comparator.BDKDeSPS09

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-! ## §3: Clifford–Cauchy and Clifford–Stokes theorems ([BDKDeSPS09, §3], pp. 401–405) -/

/-- **[BDKDeSPS09, (3.1)], p. 402**: the oriented volume elements
`dV(X) = dx₁ ∧ ⋯ ∧ dxₙ ∧ dy₁ ∧ ⋯ ∧ dyₙ` and `dV(X|) = dy₁ ∧ ⋯ ∧ dyₙ ∧ (−dx₁) ∧ ⋯ ∧ (−dxₙ)`
are equal. -/
theorem equation_3_1 (N : ℕ) : volFormX (N := N) = volFormXJ := sorry

/-- **[BDKDeSPS09, Theorem 3.1], p. 402 (Clifford–Stokes)**:
`∫_{∂Γ} f dσ_X g = ∫_Γ ((f∂_X)g + f(∂_X g)) dV(X)` for `f`, `g` of class `C¹`. -/
theorem theorem_3_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U)
    (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ cliffordNormal D ζ) * g (𝔢 ζ)) =
      hVol D (fun x => cRightDirac f x * g x + f x * cDirac g x) := sorry

/-- **[BDKDeSPS09, Theorem 3.2], p. 403 (Clifford–Cauchy)**: `∫_{∂Γ} dσ_X g = 0` for `g`
`∂_X`-monogenic. -/
theorem theorem_3_2 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0) :
    hIntegral D (fun ζ => ((1 : ℂ) ⊗ₜ cliffordNormal D ζ) * g (𝔢 ζ)) = 0 := sorry

/-- **[BDKDeSPS09, Corollary 3.1], p. 403**: `∫_{∂Γ} f dσ_{X|} g = ∫_Γ ((f∂_{X|})g + f(∂_{X|}g)) dV`,
and `∫_{∂Γ} dσ_{X|} g = 0` for `g` `∂_{X|}`-monogenic. -/
theorem corollary_3_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U)
    (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) =
        hVol D (fun x => cRightDiracJ f x * g x + f x * cDiracJ g x) ∧
      ((∀ x ∈ domainInner D, cDiracJ g x = 0) →
        hIntegral D (fun ζ => ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) = 0) := sorry

/-- **[BDKDeSPS09, (3.2)–(3.3)], p. 405**: the Hermitean surface elements
`dσ_Z = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_X − i dσ_{X|})` and `dσ_{Z†} = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_X + i dσ_{X|})`
are `Σⱼ𝔣ⱼ†dẑⱼ` and `Σⱼ𝔣ⱼdẑⱼᶜ`. -/
theorem equation_3_2_3_3 (N : ℕ) :
    surfZ (N := N) = ∑ j, lmulF (hermWittDagger j) (dzHat j) ∧
      surfZDagger (N := N) = ∑ j, lmulF (hermWitt j) (dzcHat j) := sorry

/-- **[BDKDeSPS09, (3.4)], p. 405**: `dV(X) = (−1)^{n(n−1)/2}(i/2)ⁿ dW(Z, Z†)`. -/
theorem equation_3_4 (N : ℕ) :
    volForm (N := N) = ((-1 : ℂ) ^ (N * (N - 1) / 2) * (Complex.I / 2) ^ N) • hermVolForm := sorry

/-- **[BDKDeSPS09, Theorem 3.3], p. 405 (Hermitean Clifford–Stokes)**:
`∫_{∂Γ} f dσ_Z g = ∫_Γ ((f∂_Z)g + f(∂_Z g)) dW` and
`∫_{∂Γ} f (−dσ_{Z†}) g = ∫_Γ ((f∂_{Z†})g + f(∂_{Z†} g)) dW`. -/
theorem theorem_3_3 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U)
    (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => f (𝔢 ζ) * hermSurface D ζ * g (𝔢 ζ)) =
        hVolW D (fun x => hRightDiracZ f x * g x + f x * hDiracZ g x) ∧
      hIntegral D (fun ζ => f (𝔢 ζ) * -hermSurfaceDagger D ζ * g (𝔢 ζ)) =
        hVolW D (fun x => hRightDiracZDagger f x * g x + f x * hDiracZDagger g x) := sorry

/-- **[BDKDeSPS09, Theorem 3.4], p. 405 (Hermitean Clifford–Cauchy)**: for `g` h-monogenic,
`∫_{∂Γ} dσ_Z g = 0` and `∫_{∂Γ} dσ_{Z†} g = 0`. -/
theorem theorem_3_4 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermSurface D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 := sorry

/-! ## §4: Cauchy integral formulae ([BDKDeSPS09, §4], pp. 405–412) -/

/-- **[BDKDeSPS09, (4.3)–(4.4)], p. 406**: `∂_X E = δ` and `∂_{X|} E| = δ`, `E| = 𝒥[E]`. -/
theorem equation_4_3_4_4 (hn : 0 < n) :
    diracD (fundamentalSolutionD (n + n)) = deltaD _ ∧
      twistedDiracD n (twistedFundamentalSolutionD n) = deltaD _ := sorry

/-- **[BDKDeSPS09, Lemma 4.1, (4.5)–(4.6)], pp. 406–407**, with `β = Σⱼ𝔣ⱼ†𝔣ⱼ`:
`∂_X E| = −(i/n)(2β − n)δ + 2n(1/a_{2n}) Fp XX|/|X|^{2n+2} − 2i(2β − n)(1/a_{2n}) Fp 1/|X|^{2n}`,
`∂_{X|} E = (i/n)(2β − n)δ + 2n(1/a_{2n}) Fp X|X/|X|^{2n+2} + 2i(2β − n)(1/a_{2n}) Fp 1/|X|^{2n}`. -/
theorem lemma_4_1 (hn : 0 < n) :
    diracD (twistedFundamentalSolutionD n) =
        (-(Complex.I / n)) • lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (deltaD _) +
          (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • fpXXJ n -
          (2 * Complex.I / sphereArea (n + n)) •
            lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (distT (n + n) (-((n + n : ℕ) : ℂ))) ∧
      twistedDiracD n (fundamentalSolutionD (n + n)) =
        (Complex.I / n) • lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (deltaD _) +
          (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • fpXJX n +
          (2 * Complex.I / sphereArea (n + n)) •
            lmulD ((2 : ℂ) • spinEulerD n - (n : ℂ) • 1) (distT (n + n) (-((n + n : ℕ) : ℂ))) := sorry

/-- **[BDKDeSPS09, Lemma 4.1, (4.5)] as printed fails**, p. 406: with the printed
`β = ½Σⱼ(1 − i eⱼe_{n+j})` the right-hand side of (4.5) is not `∂_X E|`. -/
theorem lemma_4_1_printed (hn : 0 < n) :
    diracD (twistedFundamentalSolutionD n) ≠
      (-(Complex.I / n)) • lmulD ((2 : ℂ) • spinEulerPrintedD n - (n : ℂ) • 1) (deltaD _) +
        (((n + n : ℕ) / sphereArea (n + n) : ℝ) : ℂ) • fpXXJ n -
        (2 * Complex.I / sphereArea (n + n)) •
          lmulD ((2 : ℂ) • spinEulerPrintedD n - (n : ℂ) • 1) (distT (n + n) (-((n + n : ℕ) : ℂ))) := sorry

/-- **[BDKDeSPS09, (4.7)–(4.8)], p. 407**: `𝓔 = −(E + iE|)` and `𝓔† = E − iE|` are the regular
distributions of `2Z/(a_{2n}|Z|^{2n})` and `2Z†/(a_{2n}|Z|^{2n})`. -/
theorem equation_4_7_4_8 (hn : 0 < n) (φ : 𝓓(euclideanOpens (n + n), ℝ)) :
    hermKernelD n φ = ∑ j, ((∫ y, (1 / sphereArea (n + n)) *
        (y j / euclideanNorm y ^ (n + n)) * φ y : ℝ) : ℂ) •
          (cliffordE j + Complex.I • cliffordJD n (cliffordE j)) ∧
      hermKernelDaggerD n φ = ∑ j, ((∫ y, (1 / sphereArea (n + n)) *
        (y j / euclideanNorm y ^ (n + n)) * φ y : ℝ) : ℂ) •
          -(cliffordE j - Complex.I • cliffordJD n (cliffordE j)) := sorry

/-- **[BDKDeSPS09, Lemma 4.2], p. 407**: `∂_Z 𝓔 = (1/n)βδ + (2/a_{2n})β Fp 1/r^{2n}
− (2/a_{2n}) n Fp Z†Z/r^{2n+2}`, `∂_{Z†} 𝓔 = 0`, `∂_Z 𝓔† = 0`, `∂_{Z†} 𝓔† = (1/n)(n − β)δ
+ (2/a_{2n})(n − β) Fp 1/r^{2n} − (2/a_{2n}) n Fp ZZ†/r^{2n+2}`. -/
theorem lemma_4_2 (hn : 0 < n) :
    hDiracZD n (hermKernelD n) = (1 / n : ℂ) • lmulD (spinEulerD n) (deltaD _) +
        (2 / sphereArea (n + n) : ℂ) • lmulD (spinEulerD n) (distT (n + n) (-((n + n : ℕ) : ℂ))) -
          (2 / sphereArea (n + n) * n : ℂ) • fpZdZ n ∧
      hDiracZDaggerD n (hermKernelD n) = 0 ∧ hDiracZD n (hermKernelDaggerD n) = 0 ∧
      hDiracZDaggerD n (hermKernelDaggerD n) =
        (1 / n : ℂ) • lmulD ((n : ℂ) • 1 - spinEulerD n) (deltaD _) +
          (2 / sphereArea (n + n) : ℂ) •
            lmulD ((n : ℂ) • 1 - spinEulerD n) (distT (n + n) (-((n + n : ℕ) : ℂ))) -
          (2 / sphereArea (n + n) * n : ℂ) • fpZZd n := sorry

/-- **[BDKDeSPS09, Theorem 4.1], p. 407**: `D_{(Z,Z†)} 𝓔 = δ`: the diagonal entries are
`∂_Z 𝓔 + ∂_{Z†} 𝓔† = δ`, the off-diagonal ones `∂_Z 𝓔† + ∂_{Z†} 𝓔 = 0`. -/
theorem theorem_4_1 (hn : 0 < n) :
    hDiracZD n (hermKernelD n) + hDiracZDaggerD n (hermKernelDaggerD n) = deltaD _ ∧
      hDiracZD n (hermKernelDaggerD n) + hDiracZDaggerD n (hermKernelD n) = 0 := sorry

/-- **[BDKDeSPS09, §4], p. 408**: `4 D_{(Z,Z†)} (D_{(Z,Z†)})† = diag(Δ_{2n}, Δ_{2n})`. -/
theorem section_4_laplacian (T : CliffordDist (n + n)) :
    (4 : ℂ) • (hDiracZD n (hDiracZDaggerD n T) + hDiracZDaggerD n (hDiracZD n T)) = lapD T ∧
      (4 : ℂ) • (hDiracZD n (hDiracZD n T) + hDiracZDaggerD n (hDiracZDaggerD n T)) = 0 := sorry

/-- **[BDKDeSPS09, Definition 4.1, (4.9)–(4.10)], p. 408**: `G₁₂ = [[g₁, g₂], [g₂, g₁]]` is
H-monogenic iff `D_{(Z,Z†)} G₁₂ = O`, i.e. `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`. -/
theorem definition_4_1 (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 := sorry

/-- **[BDKDeSPS09, §4], p. 408**: `G₀ = diag(g, g)` is H-monogenic iff `g` is h-monogenic. -/
theorem section_4_G0 (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g 0 x ↔ (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) := sorry

/-- **[BDKDeSPS09, Theorem 4.2], p. 409 (matrix Stokes)**:
`∫_{∂Γ} F dΣ G = ∫_Γ [(F D_{(Z,Z†)})G + F(D_{(Z,Z†)}G)] dW(Z, Z†)`, on first rows. -/
theorem theorem_4_2 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f₁ f₂ g₁ g₂ : 𝔼 → 𝔸}
    (hf₁ : PartsContDiffOn f₁ U) (hf₂ : PartsContDiffOn f₂ U) (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    (hIntegral D (fun ζ => (circMul (circMul (f₁ (𝔢 ζ), f₂ (𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).1),
      hIntegral D (fun ζ => (circMul (circMul (f₁ (𝔢 ζ), f₂ (𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).2)) =
    (hVolW D (fun x => (circMul (hRightDiracZ f₁ x + hRightDiracZDagger f₂ x,
        hRightDiracZDagger f₁ x + hRightDiracZ f₂ x) (g₁ x, g₂ x) +
          circMul (f₁ x, f₂ x) (hDiracZ g₁ x + hDiracZDagger g₂ x,
            hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
      hVolW D (fun x => (circMul (hRightDiracZ f₁ x + hRightDiracZDagger f₂ x,
        hRightDiracZDagger f₁ x + hRightDiracZ f₂ x) (g₁ x, g₂ x) +
          circMul (f₁ x, f₂ x) (hDiracZ g₁ x + hDiracZDagger g₂ x,
            hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) := sorry

/-- **[BDKDeSPS09, Theorem 4.3], p. 409 (Hermitean Cauchy–Pompeiu), `Y ∈ Γ⁺`**:
`∫_{∂Γ} 𝓔(Z − V) dΣ G₁₂ − ∫_Γ 𝓔(Z − V)[D_{(Z,Z†)}G₁₂] dW = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`. -/
theorem theorem_4_3_inner (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := sorry

/-- **[BDKDeSPS09, Theorem 4.3], p. 409, `Y ∈ Γ⁻`**: the same difference is `O`. -/
theorem theorem_4_3_outer (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainOuter D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 := sorry

/-- **[BDKDeSPS09, Theorem 4.4], p. 411 (Hermitean Cauchy integral formula I)**: for `G₁₂`
H-monogenic, `∫_{∂Γ} 𝓔(Z − V) dΣ G₁₂ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` in `Γ⁺`, `O` in `Γ⁻`. -/
theorem theorem_4_4 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hmon : ∀ x ∈ domainInner D, IsHMonogenicAt g₁ g₂ x) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then (hermConst n • g₁ Y, hermConst n • g₂ Y) else 0 := sorry

/-- **[BDKDeSPS09, Theorem 4.5, (4.11)], p. 411 (Hermitean Cauchy integral formula II)**: for `g`
h-monogenic, `∫_{∂Γ} 𝓔(Z − V) dΣ G₀ = (−1)^{n(n+1)/2}(2i)ⁿ G₀(Y)` in `Γ⁺`, `O` in `Γ⁻`. -/
theorem theorem_4_5 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y =
      if Y ∈ domainInner D then (hermConst n • g Y, 0) else 0 := sorry

/-! ## §5: the Martinelli–Bochner formula revisited ([BDKDeSPS09, §5], pp. 412–414) -/

/-- **[BDKDeSPS09, (5.2)], p. 412**: `𝔣₁†𝔣₂† ⋯ 𝔣ₙ† I ≠ 0`, the generator of `𝕊ₙ`, killed by every `𝔣ⱼ†`. -/
theorem equation_5_2 : topSpinor n ≠ 0 ∧ ∀ j, (complexEucGens (n + 1 + (n + 1))).wittDagger j *
    topSpinor n = 0 := sorry

/-- **[BDKDeSPS09, §5], p. 413**: `g = gₙ 𝔣₁† ⋯ 𝔣ₙ† I` is h-monogenic iff `gₙ` is holomorphic,
`∂_{z̄ⱼ}gₙ = 0`. -/
theorem section_5_hMonogenic_iff {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    (cDirac (fun y => φ y • topSpinor n) x = 0 ∧ cDiracJ (fun y => φ y • topSpinor n) x = 0) ↔
      ∀ j, dzbar n φ x j = 0 := sorry

/-- **[BDKDeSPS09, §5], p. 413**: the entries of `𝓔(Z − V) dΣ G₀(X)`: `dσ_Z g = 0`, and the first
entry is `−𝓔†(Z − V) dσ_{Z†} g = −(2/(a_{2n}ρ^{2n})) Σⱼ (zⱼᶜ − vⱼᶜ) dẑⱼᶜ gₙ 𝔣₁† ⋯ 𝔣ₙ† I`. -/
theorem section_5_integrand (D : SmoothDomain (n + 1 + n + 1)) (x : 𝔼)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) (c : ℂ) :
    hermSurface D ζ * topSpinor n = 0 ∧
      (circMul (circMul (hermKernel x, hermKernelDagger x)
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (c • topSpinor n, 0)).1 =
          (-(hermRadial x * c * ∑ j, zbarC n j x * dzcN D j ζ)) • topSpinor n := sorry

/-- **[BDKDeSPS09, §5], p. 414 (the Martinelli–Bochner formula)**:
`(−1)^{n(n+1)/2} gₙ(Y) = −∫_{∂Γ} ((n − 1)!/(2πi)ⁿ)(1/ρ^{2n}) Σⱼ (zⱼᶜ − vⱼᶜ) dẑⱼᶜ gₙ(X)`. -/
theorem section_5_martinelli_bochner (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
      -∫ ζ, ((n.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ (n + 1)) *
        ((1 / euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
          ∑ j, (zbarC n j (𝔢 ζ) - zbarC n j Y) * dzcN D j ζ * φ (𝔢 ζ) ∂D.surfaceMeasure := sorry

/-- **[BDKDeSPS09, §5], p. 414, the second statement**:
`∫_{∂Γ} (zⱼ − vⱼ)/ρ^{2n} dẑₖᶜ gₙ = ∫_{∂Γ} (zₖ − vₖ)/ρ^{2n} dẑⱼᶜ gₙ`. -/
theorem section_5_second (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D)
    (j k : Fin (n + 1)) :
    ∫ ζ, (zC n j (𝔢 ζ) - zC n j Y) / ((euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
        dzcN D k ζ * φ (𝔢 ζ) ∂D.surfaceMeasure =
      ∫ ζ, (zC n k (𝔢 ζ) - zC n k Y) / ((euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
        dzcN D j ζ * φ (𝔢 ζ) ∂D.surfaceMeasure := sorry

end CliffordAnalysis.Comparator.BDKDeSPS09
