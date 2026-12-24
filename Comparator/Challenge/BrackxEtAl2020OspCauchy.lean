/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.DiracWeyl.QuaternionicSplitting
public import CliffordAnalysis.Hermitian.HermitianCauchyKernelK
public import CliffordAnalysis.Hermitian.HermitianHilbertSplitting
public import CliffordAnalysis.Hermitian.HermitianKoppelman
public import CliffordAnalysis.Quaternionic.QuaternionicFundamentalSolution
public import CliffordAnalysis.Quaternionic.QuaternionicHermitianCauchy

/-!
# The comparator challenge: [BDeSLS20]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2020OspCauchy.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

open scoped TensorProduct Distributions NNReal

open Classical

namespace CliffordAnalysis.Comparator.BDeSLS20

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝛃" => CliffordGens.spinElt (complexEucGens (n + 1 + (n + 1)))

/-! ## §1: Introduction (pp. 1–3) -/

/-- **[BDeSLS20, (1)], p. 2**: the Cauchy integral formula in the plane, read as the case `n = 1`
of the Martinelli–Bochner formula (2) on a smooth domain of `ℂ ≅ ℝ²`:
`−f(z) = −(1/(2πi)) ∫_{∂D} (z̄ − ξ̄)/|ξ − z|² dξ f(ξ)`, the form `dξ` read at the normal. -/
theorem equation_1 (D : SmoothDomain (0 + 1 + 0 + 1)) {U : Set (EuclideanPoint (0 + 1 + 0 + 1))}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {φ : EuclideanPoint (0 + 1 + 0 + 1) → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar 0 φ x j = 0) {Y : EuclideanPoint (0 + 1 + 0 + 1)}
    (hY : Y ∈ domainInner D) :
    (-1 : ℂ) ^ ((0 + 1) * (0 + 2) / 2) * φ Y =
      -∫ ζ, (((0 : ℕ).factorial : ℂ) / (2 * Real.pi * Complex.I) ^ (0 + 1)) *
        ((1 / euclideanNorm (euclideanSpaceEquiv _ ζ - Y) ^ (0 + 1 + 0 + 1) : ℝ) : ℂ) *
          ∑ j, (zbarC 0 j (euclideanSpaceEquiv _ ζ) - zbarC 0 j Y) * dzcN D j ζ *
            φ (euclideanSpaceEquiv _ ζ) ∂D.surfaceMeasure := sorry

/-- **[BDeSLS20, (2)–(3)], p. 2 (the Martinelli–Bochner formula)**: for `f` holomorphic in `D` and
of class `C¹` near its closure, `f(z) = ∫_{∂D} f(ξ) U(ξ, z)` with the kernel (3), its forms read
on `∂D` and reordered as in [BDKDeSPS09, §5] (the sign `(−1)^{n(n+1)/2}` of the reordering). -/
theorem equation_2_3 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
      -∫ ζ, ((n.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ (n + 1)) *
        ((1 / euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
          ∑ j, (zbarC n j (𝔢 ζ) - zbarC n j Y) * dzcN D j ζ * φ (𝔢 ζ) ∂D.surfaceMeasure := sorry

/-- **[BDeSLS20, (4)], p. 3 (the Euclidean Cauchy integral formula)**: for `f` monogenic in `D` and
of class `C¹` near its closure, `∫_{∂D} E(Y − X) dσ_Y f(Y) = f(X)` for `X ∈ D`. -/
theorem equation_4 {m : ℕ} (D : SmoothDomain (m + 1)) {f : EuclideanPoint (m + 1) →
    EuclideanCliffordAlgebra (m + 1)} {U : Set (EuclideanPoint (m + 1))} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hmon : ∀ y ∈ domainInner D, smoothDirac f y = 0) {x : EuclideanPoint (m + 1)}
    (hx : x ∈ domainInner D) :
    boundaryFlux D (fun y => fundamentalSolution (m + 1) (y - x)) f = cliffordCoordinates f x := sorry

/-- **[BDeSLS20, (5)], p. 3 (the Euclidean Cauchy transform)**: `g = ∫_{∂D} E(Y − X) dσ_Y h(Y)` is
monogenic in `D⁺ ∪ D⁻` and `g(X) → 0` as `X → ∞`. -/
theorem equation_5 {m : ℕ} (D : SmoothDomain (m + 1)) (hm : 2 ≤ m + 1)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanCliffordAlgebra (m + 1)}
    (hu : Integrable (fun ζ => euclideanCliffordCoordinateEquiv (m + 1) (u ζ)) D.surfaceMeasure) :
    SmoothMonogenicOnNhd (hypersurfaceCauchy D u) (domainBoundary D)ᶜ ∧
      Tendsto (cliffordCoordinates (hypersurfaceCauchy D u)) (cocompact _) (𝓝 0) := sorry

/-! ## §2: Hermitian monogenicity (pp. 4–6) -/

/-- **[BDeSLS20, §2], p. 4**: the Witt basis is isotropic, `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0`,
`𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ† = 0`, and `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem section_2_witt (j k : Fin (n + 1)) :
    (𝔖).witt j * (𝔖).witt k + (𝔖).witt k * (𝔖).witt j = 0 ∧
      (𝔖).wittDagger j * (𝔖).wittDagger k + (𝔖).wittDagger k * (𝔖).wittDagger j = 0 ∧
      (𝔖).witt j * (𝔖).wittDagger k + (𝔖).wittDagger k * (𝔖).witt j = if j = k then 1 else 0 := sorry

/-- **[BDeSLS20, §2], p. 4**: the Hermitean vector variables `z = Σₖ zₖ𝔣ₖ`, `z† = Σₖ zₖᶜ𝔣ₖ†`. -/
theorem section_2_variables (x : 𝔼) :
    hermZ x = ∑ j, zC n j x • (𝔖).witt j ∧ hermZDagger x = ∑ j, zbarC n j x • (𝔖).wittDagger j := sorry

/-- **[BDeSLS20, §2], p. 5**: the Hermitean kernels `E(z) = −E(X) + iE_I(X) = (2/a_{2n}) z/|z|^{2n}`
and `E†(z) = E(X) + iE_I(X) = (2/a_{2n}) z†/|z|^{2n}` (in the library's signs `𝓔 = −(E + iE|)`,
`𝓔† = E − iE|`, `E| = −E_I`). -/
theorem section_2_kernels (x : 𝔼) :
    hermKernel x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
        euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZ x ∧
      hermKernelDagger x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
        euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZDagger x := sorry

/-- **[BDeSLS20, (7)–(8)], p. 5**: in the sense of distributions on `ℝ^{2n}`,
`∂_z E = (1/n)βδ + (2/a_{2n})β Fp 1/|z|^{2n} − (2/a_{2n}) n Fp z†z/|z|^{2n+2}` and
`∂_z† E† = (1/n)(n − β)δ + (2/a_{2n})(n − β) Fp 1/|z|^{2n} − (2/a_{2n}) n Fp zz†/|z|^{2n+2}`
(printed with `2p`, `a_{4p}`, the dimension of §5). -/
theorem equation_7_8 {m : ℕ} (hm : 0 < m) :
    hDiracZD m (hermKernelD m) = (1 / m : ℂ) • lmulD (spinEulerD m) (deltaD _) +
        (2 / sphereArea (m + m) : ℂ) • lmulD (spinEulerD m) (distT (m + m) (-((m + m : ℕ) : ℂ))) -
          (2 / sphereArea (m + m) * m : ℂ) • fpZdZ m ∧
      hDiracZDaggerD m (hermKernelDaggerD m) =
        (1 / m : ℂ) • lmulD ((m : ℂ) • 1 - spinEulerD m) (deltaD _) +
          (2 / sphereArea (m + m) : ℂ) •
            lmulD ((m : ℂ) • 1 - spinEulerD m) (distT (m + m) (-((m + m : ℕ) : ℂ))) -
          (2 / sphereArea (m + m) * m : ℂ) • fpZZd m := sorry

/-- **[BDeSLS20, §2], p. 5**: `D_(z,z†) 𝐄(z) = δ(z)` for the circulant matrices
`D_(z,z†) = [[∂_z, ∂_z†], [∂_z†, ∂_z]]`, `𝐄 = [[E, E†], [E†, E]]`, on first rows. -/
theorem section_2_matrix {m : ℕ} (hm : 0 < m) :
    hDiracZD m (hermKernelD m) + hDiracZDaggerD m (hermKernelDaggerD m) = deltaD _ ∧
      hDiracZD m (hermKernelDaggerD m) + hDiracZDaggerD m (hermKernelD m) = 0 := sorry

/-- **[BDeSLS20, §2], p. 5**: `4 D_(z,z†) D†_(z,z†) = Δ_{2n}` (diagonal). -/
theorem section_2_laplacian {m : ℕ} (T : CliffordDist (m + m)) :
    (4 : ℂ) • (hDiracZD m (hDiracZDaggerD m T) + hDiracZDaggerD m (hDiracZD m T)) = lapD T ∧
      (4 : ℂ) • (hDiracZD m (hDiracZD m T) + hDiracZDaggerD m (hDiracZDaggerD m T)) = 0 := sorry

/-- **[BDeSLS20, §2], p. 6**: the circulant matrix `G₁₂ = [[g₁, g₂], [g₂, g₁]]` is hermitian
monogenic iff `D_(z,z†) G₁₂ = O`, i.e. `∂_z g₁ + ∂_z† g₂ = 0 = ∂_z† g₁ + ∂_z g₂`. -/
theorem section_2_hMonogenic (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 := sorry

/-- **[BDeSLS20, §2], p. 6**: for the diagonal `G₀ = diag(g, g)` hermitian monogenicity of `G₀` is
that of `g`. -/
theorem section_2_G0 {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    IsHMonogenicAt g 0 x ↔ cDirac g x = 0 ∧ cDiracJ g x = 0 := sorry

/-! ## §3: The Cauchy integral formula in the hermitian case (pp. 6–10) -/

/-- **[BDeSLS20, (9)–(10)], p. 6, and the hermitian forms of p. 6**: `dσ_z = Σⱼ 𝔣ⱼ† dẑⱼ`,
`dσ_z† = −Σⱼ 𝔣ⱼ dẑⱼᶜ`, the library's `dσ_Z`, `dσ_{Z†}` being these forms with the sign of
[BDKDeSPS09] for `dσ_{Z†}` and its normalization `(−1)^{n(n+1)/2}(2i)ⁿ` of the reordering. -/
theorem equation_9_10 (N : ℕ) :
    surfZ (N := N) = ∑ j, lmulF (hermWittDagger j) (dzHat j) ∧
      surfZDagger (N := N) = ∑ j, lmulF (hermWitt j) (dzcHat j) := sorry

/-- **[BDeSLS20, (11)], p. 7**: for a hermitian monogenic circulant matrix function `G₁₂` near the
closure of `D`, `∫_{∂D} 𝐄(v − z) dΣ_(v,v†) G₁₂(Y) = (−2i)ⁿ G₁₂(X)` in `D` (library constant
`(−1)^{n(n+1)/2}(2i)ⁿ`), and `O` outside `closure D`. -/
theorem equation_11 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hmon : ∀ x ∈ domainInner D, IsHMonogenicAt g₁ g₂ x) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then (hermConst n • g₁ Y, hermConst n • g₂ Y) else 0 := sorry

/-- **[BDeSLS20, (12)–(13)], p. 7**: for `g` hermitian monogenic near the closure of `D`, the first
entry of `∫_{∂D} 𝐄(v − z) dΣ G₀` reproduces `(−2i)ⁿ g(X)` (12) and the second vanishes (13). -/
theorem equation_12_13 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y =
      if Y ∈ domainInner D then (hermConst n • g Y, 0) else 0 := sorry

/-- **[BDeSLS20, Remark 2], p. 10**: with values in `Sⁿ`, `g = F 𝔣₁†⋯𝔣ₙ†I` is hermitian monogenic
iff `F` is holomorphic, `∂_{z̄ⱼ}F = 0`, and then (12) is the Martinelli–Bochner formula
(`equation_2_3`). -/
theorem remark_2 {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    (cDirac (fun y => φ y • topSpinor n) x = 0 ∧ cDiracJ (fun y => φ y • topSpinor n) x = 0) ↔
      ∀ j, dzbar n φ x j = 0 := sorry


/-- **[BDeSLS20, §3], pp. 8–9 (the spinor degrees)**: `β𝓔 = 𝓔β − 𝓔`, `β𝓔† = 𝓔†β + 𝓔†`,
`βdσ_Z = dσ_Zβ + dσ_Z`, `βdσ_{Z†} = dσ_{Z†}β − dσ_{Z†}`; hence `𝓔 dσ_Z` and `𝓔† dσ_{Z†}` commute
with `β`, while `𝓔 dσ_{Z†}` lowers and `𝓔† dσ_Z` raises the degree by two. -/
theorem section_3_degree (D : SmoothDomain (n + 1 + n + 1)) (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * hermKernel x = hermKernel x * 𝛃 - hermKernel x ∧
      𝛃 * hermKernelDagger x = hermKernelDagger x * 𝛃 + hermKernelDagger x ∧
      𝛃 * hermSurface D ζ = hermSurface D ζ * 𝛃 + hermSurface D ζ ∧
      𝛃 * hermSurfaceDagger D ζ = hermSurfaceDagger D ζ * 𝛃 - hermSurfaceDagger D ζ ∧
      𝛃 * (hermKernel x * hermSurface D ζ) = hermKernel x * hermSurface D ζ * 𝛃 ∧
      𝛃 * (hermKernelDagger x * hermSurfaceDagger D ζ) =
        hermKernelDagger x * hermSurfaceDagger D ζ * 𝛃 ∧
      𝛃 * (hermKernel x * hermSurfaceDagger D ζ) =
        hermKernel x * hermSurfaceDagger D ζ * 𝛃 - (2 : ℂ) • (hermKernel x * hermSurfaceDagger D ζ) ∧
      𝛃 * (hermKernelDagger x * hermSurface D ζ) =
        hermKernelDagger x * hermSurface D ζ * 𝛃 + (2 : ℂ) • (hermKernelDagger x * hermSurface D ζ) := sorry

/-- **[BDeSLS20, §3], p. 8**: `∂_Z` raises and `∂_{Z†}` lowers the spinor degree by one,
`∂_Z(βg) = (β − 1)∂_Z g`, `∂_{Z†}(βg) = (β + 1)∂_{Z†} g`; so h-monogenicity of `g` passes to `βg`,
and for `g` of a fixed degree monogenicity is h-monogenicity. -/
theorem section_3_dirac_degree {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    hDiracZ (fun y => 𝛃 * g y) x = 𝛃 * hDiracZ g x - hDiracZ g x ∧
      hDiracZDagger (fun y => 𝛃 * g y) x = 𝛃 * hDiracZDagger g x + hDiracZDagger g x ∧
      ((cDirac g x = 0 ∧ cDiracJ g x = 0) →
        cDirac (fun y => 𝛃 * g y) x = 0 ∧ cDiracJ (fun y => 𝛃 * g y) x = 0) ∧
      ∀ r : ℂ, (∀ y, 𝛃 * g y = r • g y) → (cDirac g x = 0 ↔ (cDirac g x = 0 ∧ cDiracJ g x = 0)) := sorry

/-- **[BDeSLS20, Proposition 1], p. 9**: for `g` h-monogenic in `Γ⁺` and `C¹` near its closure,
(12) `∫_{∂Γ} (𝓔 dσ_Z − 𝓔† dσ_{Z†}) g = c g(Y)` together with the non-trivial identities (15)
`∫ 𝓔 dσ_{Z†} g = 0` and (16) `∫ 𝓔† dσ_Z g = 0`, `Y ∈ Γ⁺` (`c = hermConst n`, the paper's
`(−2i)ⁿ`; the paper's `dσ_{z†}` is `−dσ_{Z†}`). -/
theorem proposition_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) -
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) =
      hermConst n • g Y ∧
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 := sorry

/-- **[BDeSLS20, §3], p. 10, the kernel `K`**: `K = ∂_Z 𝓔 = −∂_{Z†} 𝓔†` off the origin. -/
theorem section_3_K {w : 𝔼} (hw : w ≠ 0) :
    hermKernelK w = hDiracZ hermKernel w ∧ hermKernelK w = -hDiracZDagger hermKernelDagger w := sorry

/-- **[BDeSLS20, §3], p. 10, the closed form of `K`**: off the origin
`K(w) = 2/(a|w|^{2n+2}) (|w|² β − n Z†Z)`, equivalently `2/(a|w|^{2n+2}) (β ZZ† + (β − n) Z†Z)`
(`a` the area of the unit sphere; library `n + 1` = paper `n`). -/
theorem section_3_K_closed_form {w : 𝔼} (hw : w ≠ 0) :
    hermKernelK w = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ * euclideanNorm w ^ (n + 1 + n + 1 + 2)) : ℝ) : ℂ) •
        (((euclideanNorm w ^ 2 : ℝ) : ℂ) • 𝛃 - ((n + 1 : ℕ) : ℂ) • (hermZDagger w * hermZ w)) ∧
      hermKernelK w = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ * euclideanNorm w ^ (n + 1 + n + 1 + 2)) : ℝ) : ℂ) •
        (𝛃 * (hermZ w * hermZDagger w) +
          (𝛃 - ((n + 1 : ℕ) : ℂ) • (1 : 𝔸)) * (hermZDagger w * hermZ w)) := sorry

/-- **[BDeSLS20, §3], p. 10**: `K` is h-monogenic off the origin. -/
theorem section_3_K_monogenic {w : 𝔼} (hw : w ≠ 0) :
    cDirac hermKernelK w = 0 ∧ cDiracJ hermKernelK w = 0 := sorry

/-- **[BDeSLS20, §3], p. 10, the identities of `K`**: for `g` h-monogenic in `Γ⁺` and `C¹` near its
closure, `∫_{∂Γ} K(X − Y) dσ_Z g = 0 = ∫_{∂Γ} K(X − Y) dσ_{Z†} g` for `Y ∈ Γ⁺ ∪ Γ⁻`, by
differentiating (12) under the integral sign. -/
theorem section_3_K_integrals (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernelK (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernelK (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 := sorry

/-! ## §4: The Cauchy transform in the hermitian case (pp. 10–17) -/

/-- **[BDeSLS20, §4], p. 10**: the Hermitean Cauchy transform `G₁₂` of the diagonal matrix with
entry `h ∈ L²(∂Γ)` has entries `g₁ = ½c(C h + C| h)`, `g₂ = ½c(−C h + C| h)` off `∂Γ`, and
`D_(z,z†) G₁₂ = O` there: `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`. -/
theorem section_4_system {D : SmoothDomain (n + 1 + n + 1)} (h : HermL2 D) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    hermCauchyTransform D h Y = ((hermConst n / 2) • (cCauchyL2 h Y + cTwistedCauchyL2 h Y),
        (hermConst n / 2) • (-cCauchyL2 h Y + cTwistedCauchyL2 h Y)) ∧
      IsHMonogenicAt (fun Y => (hermCauchyTransform D h Y).1)
        (fun Y => (hermCauchyTransform D h Y).2) Y := sorry

/-- **[BDeSLS20, §4], pp. 10–11, the two possibilities**: if `g₂ = 0` in `Γ⁺` then `g₁` is
h-monogenic in `Γ⁺`; if `g₁ = 0` in `Γ⁺` then `g₂` is. -/
theorem section_4_possibilities {D : SmoothDomain (n + 1 + n + 1)} {h : HermL2 D} {x : 𝔼}
    (hx : x ∈ domainInner D) :
    ((∀ Y ∈ domainInner D, (hermCauchyTransform D h Y).2 = 0) →
      cDirac (fun Y => (hermCauchyTransform D h Y).1) x = 0 ∧
        cDiracJ (fun Y => (hermCauchyTransform D h Y).1) x = 0) ∧
    ((∀ Y ∈ domainInner D, (hermCauchyTransform D h Y).1 = 0) →
      cDirac (fun Y => (hermCauchyTransform D h Y).2) x = 0 ∧
        cDiracJ (fun Y => (hermCauchyTransform D h Y).2) x = 0) := sorry

/-- **[BDeSLS20, (17)–(18)], pp. 11–12**: under (17) (`g₂ = 0` in `Γ⁺`) the Euclidean Cauchy
transform `g = C h` of (18) is `c⁻¹ g₁`, hence h-monogenic in `Γ⁺`. -/
theorem equation_17_18 {D : SmoothDomain (n + 1 + n + 1)} {h : HermL2 D}
    (h17 : ∀ Y ∈ domainInner D, (hermCauchyTransform D h Y).2 = 0) {x : 𝔼}
    (hx : x ∈ domainInner D) :
    cCauchyL2 h x = (hermConst n)⁻¹ • (hermCauchyTransform D h x).1 ∧
      cDirac (cCauchyL2 h) x = 0 ∧ cDiracJ (cCauchyL2 h) x = 0 := sorry

/-- **[BDeSLS20, Proposition 2], p. 12**: `h ∈ H²(∂Γ)` satisfying (20) lies in `𝐇²(∂Γ)`; indeed
(17) suffices, and then `C h ∈ 𝐇²(Γ⁺)` with boundary value `h`. -/
theorem proposition_2 {D : SmoothDomain (n + 1 + n + 1)} {h : HermL2 D}
    (hh : h ∈ hermHardyBoundary D) :
    ((∀ Y ∉ domainBoundary D, (hermCauchyTransform D h Y).2 = 0) → h ∈ hHardyBoundary D) ∧
      ((∀ Y ∈ domainInner D, (hermCauchyTransform D h Y).2 = 0) → h ∈ hHardyBoundary D) := sorry

/-- **[BDeSLS20, Proposition 3], p. 13**: `h ∈ 𝐇²(∂Γ)` lies in `H²(∂Γ)` and satisfies (20); its
Cauchy transform is in `𝐇²(Γ⁺)` with boundary value `h`; so `𝐇²(∂Γ) = H²(∂Γ) ∩ {(20)}`. -/
theorem proposition_3 {D : SmoothDomain (n + 1 + n + 1)} {h : HermL2 D}
    (hh : h ∈ hHardyBoundary D) :
    h ∈ hermHardyBoundary D ∧ (∀ Y ∉ domainBoundary D, (hermCauchyTransform D h Y).2 = 0) ∧
      (cCauchyL2 h ∈ hHardyDomain D ∧ HasInnerBoundaryValueC (cCauchyL2 h) h) := sorry

/-- **[BDeSLS20, Proposition 3], p. 13, last claim**: every `h ∈ 𝐇²(∂Γ)` satisfies the stronger
(15) `∫_{∂Γ} 𝓔 dσ_{Z†} h = 0` and (16) `∫_{∂Γ} 𝓔† dσ_Z h = 0` at every `Y ∉ ∂Γ`. -/
theorem proposition_3_15_16 {D : SmoothDomain (n + 1 + n + 1)} {h : HermL2 D}
    (hh : h ∈ hHardyBoundary D) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * hermRep h ζ) = 0 ∧
      hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * hermRep h ζ) = 0 := sorry

/-- **[BDeSLS20, Propositions 2–3], pp. 12–13**: `𝐇²(∂Γ) = H²(∂Γ) ∩ {h | (20)}`. -/
theorem propositions_2_3 (D : SmoothDomain (n + 1 + n + 1)) :
    hHardyBoundary D = hermHardyBoundary D ∩
      {h | ∀ Y ∉ domainBoundary D, (hermCauchyTransform D h Y).2 = 0} := sorry

/-- **[BDeSLS20, Lemma 1], p. 13**: for `Y ∈ Γ⁺`, (i) `∫_{∂Γ} (𝓔 dσ_Z − 𝓔† dσ_{Z†}) = c`,
(ii) `∫ 𝓔† dσ_Z = 0`, (iii) `∫ 𝓔 dσ_{Z†} = 0`. -/
theorem lemma_1 (D : SmoothDomain (n + 1 + n + 1)) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ) -
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ) =
      hermConst n • (1 : 𝔸) ∧
      hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ) = 0 ∧
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ) = 0 := sorry

/-- **[BDeSLS20, Lemma 2], p. 13**: at `Ξ ∈ ∂Γ`, (i) `(1/c) Pv ∫_{∂Γ} (𝓔 dσ_Z − 𝓔† dσ_{Z†}) = ½`,
(ii) `Pv ∫ 𝓔† dσ_Z = 0`, (iii) `Pv ∫ 𝓔 dσ_{Z†} = 0`, the principal values as limits of the
truncated integrals over `∂Γ ∩ {‖X − Ξ‖ > ε}`. -/
theorem lemma_2 (D : SmoothDomain (n + 1 + n + 1)) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ) ξ ε -
        hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ) ξ ε)
      (𝓝[>] 0) ((hermConst n / 2) • (1 : 𝔸)) ∧
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ) ξ ε)
      (𝓝[>] 0) 0 ∧
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ) ξ ε)
      (𝓝[>] 0) 0 := sorry

/-- **[BDeSLS20, Lemma 3], p. 14**: for a `ν`-Hölder density `h` satisfying (17), `H[h] = H|[h]`
on `∂Γ`, equivalently `Pv ∫_{∂Γ} (𝓔† dσ_Z − 𝓔 dσ_{Z†}) h = 0`. -/
theorem lemma_3 {D : SmoothDomain (n + 1 + n + 1)} {L ν : ℝ≥0} {ξ : 𝔼₂} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {h : 𝔼₂ → 𝔸} (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF h ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF h ζ)) D.boundary)
    (h17 : ∀ Y ∈ domainInner D, (matrixCauchy D h (fun _ => 0) Y).2 = 0)
    (hξ : ξ ∈ D.boundary) :
    cplxHilbert D h ξ = cplxTwistedHilbert D h ξ ∧
      TendstoC (fun ε => hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * h ζ)
          ξ ε - hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * h ζ) ξ ε)
        (𝓝[>] 0) 0 := sorry

/-- **[BDeSLS20, Proposition 4], p. 14**: for a `ν`-Hölder density `h` satisfying (17),
`H[h](Ξ) = (2/c) Pv ∫_{∂Γ} (𝓔 dσ_Z − 𝓔† dσ_{Z†}) h`; the constants satisfy (17), and `H[1] = 1`. -/
theorem proposition_4 {D : SmoothDomain (n + 1 + n + 1)} {L ν : ℝ≥0} {ξ : 𝔼₂} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {h : 𝔼₂ → 𝔸} (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF h ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF h ζ)) D.boundary)
    (h17 : ∀ Y ∈ domainInner D, (matrixCauchy D h (fun _ => 0) Y).2 = 0)
    (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * h ζ) ξ ε -
        hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * h ζ) ξ ε)
      (𝓝[>] 0) ((hermConst n / 2) • cplxHilbert D h ξ) ∧
    (∀ Y ∈ domainInner D, (matrixCauchy D (fun _ => (1 : 𝔸)) (fun _ => 0) Y).2 = 0) ∧
      cplxHilbert D (fun _ => (1 : 𝔸)) ξ = 1 := sorry

/-- **[BDeSLS20, (21)], p. 15**: under (21), `∂_{Z†} C h = 0` off `∂Γ`, the Euclidean Cauchy
transform is h-monogenic in `Γ⁺ ∪ Γ⁻` (`∂_X = 2(∂_{Z†} − ∂_Z)` and `∂_X C h = 0`). -/
theorem equation_21 {D : SmoothDomain (n + 1 + n + 1)} {h : HermL2 D}
    (h21 : ∀ Y ∉ domainBoundary D, hDiracZDagger (cCauchyL2 h) Y = 0) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    hDiracZ (cCauchyL2 h) Y = 0 ∧ hDiracZDagger (cCauchyL2 h) Y = 0 := sorry

/-- **[BDeSLS20, Proposition 5], p. 15**: `f ∈ 𝐇²(∂Γ)` iff `f ∈ H²(∂Γ)` and (22) holds, (22) read
as `∂_{Z†} C f = 0` in `Γ⁺`, equivalently `∂_Z C f = 0` in `Γ⁺`. -/
theorem proposition_5 {D : SmoothDomain (n + 1 + n + 1)} {f : HermL2 D} :
    (f ∈ hHardyBoundary D ↔ f ∈ hermHardyBoundary D ∧
      ∀ Y ∈ domainInner D, hDiracZDagger (cCauchyL2 f) Y = 0) ∧
    (f ∈ hHardyBoundary D ↔ f ∈ hermHardyBoundary D ∧
      ∀ Y ∈ domainInner D, hDiracZ (cCauchyL2 f) Y = 0) := sorry

/-- **[BDeSLS20, Example 1, (23)–(24)], p. 16**: for `f = F 𝔣₁† ⋯ 𝔣ₙ† I`, `F` holomorphic in `Γ⁺`
and `C¹` near its closure, `dσ_Z f = 0`, `c f(Y) = −∫_{∂Γ} 𝓔† dσ_{Z†} f` (23) and
`∫_{∂Γ} 𝓔 dσ_{Z†} f = 0` (24), `Y ∈ Γ⁺`. -/
theorem example_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    (∀ ζ, hermSurface D ζ * (φ (𝔢 ζ) • topSpinor n) = 0) ∧
      hermConst n • (φ Y • topSpinor n) =
        -hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ *
          (φ (𝔢 ζ) • topSpinor n)) ∧
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ *
        (φ (𝔢 ζ) • topSpinor n)) = 0 := sorry

/-- **[BDeSLS20, Example 1, (25) and `H[hⁿ] = hⁿ`], pp. 16–17**: for `f = F 𝔣₁† ⋯ 𝔣ₙ† I`, `F`
holomorphic in `Γ⁺` and `C¹` near its closure, with trace `hⁿ` on `∂Γ`, the function (25)
`−(1/c) ∫_{∂Γ} 𝓔†(X − Y) dσ_{Z†} hⁿ` is `f` in `Γ⁺` and `0` in `Γ⁻`, and `H[hⁿ] = hⁿ = H|[hⁿ]`; more
generally `H[g] = g = H|[g]` on `∂Γ` for every `g` h-monogenic in `Γ⁺` and `C¹` near its closure. -/
theorem example_1_25 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) :
    ((∀ Y ∈ domainInner D, -(hermConst n)⁻¹ • hIntegral D (fun ζ =>
        hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * (φ (𝔢 ζ) • topSpinor n)) =
        φ Y • topSpinor n) ∧
      (∀ Y ∈ domainOuter D, hIntegral D (fun ζ =>
        hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * (φ (𝔢 ζ) • topSpinor n)) = 0) ∧
      ∀ ξ ∈ D.boundary,
        cplxHilbert D (fun ζ => φ (𝔢 ζ) • topSpinor n) ξ = φ (𝔢 ξ) • topSpinor n ∧
          cplxTwistedHilbert D (fun ζ => φ (𝔢 ζ) • topSpinor n) ξ = φ (𝔢 ξ) • topSpinor n) ∧
    ∀ {g : 𝔼 → 𝔸}, PartsContDiffOn g U → (∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) →
      ∀ ξ ∈ D.boundary, cplxHilbert D (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
        cplxTwistedHilbert D (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) := sorry

/-! ## §5: Quaternionic monogenicity (pp. 17–20) -/

section Section5

variable {p : ℕ}

/-- **[BDeSLS20, §5], p. 17**: `J_{4p}` (`quatJVec`) satisfies `J² = −1` and anticommutes with the
complex structure. -/
theorem section_5_J (v : Fin (p + p + (p + p)) → ℂ) :
    quatJVec p (quatJVec p v) = -v ∧
      complexJVec (p + p) (quatJVec p v) = -quatJVec p (complexJVec (p + p) v) := sorry

/-- **[BDeSLS20, §5], p. 19 (the quaternionic kernels and operators)**: `E^J = −E_J + iE_K`,
`E^{†J} = E_J + iE_K`, `∂_z^J = −¼(∂_J + i∂_K)`, `∂_z^{†J} = ¼(∂_J − i∂_K)` (up to the overall sign
of `∂_Z` against the paper's `∂_z`, see the module docstring), and `𝒥_J[β] = 2p − β`. -/
theorem section_5_kernels :
    quatKernelD p = -quatFundamentalSolutionJD p + Complex.I • quatFundamentalSolutionKD p ∧
      quatKernelDaggerD p = quatFundamentalSolutionJD p + Complex.I • quatFundamentalSolutionKD p ∧
      quatDiracZD p = (-(1 / 4 : ℂ)) • (quatDiracJD p + Complex.I • quatDiracKD p) ∧
      quatDiracZDaggerD p = (1 / 4 : ℂ) • (quatDiracJD p - Complex.I • quatDiracKD p) ∧
      cliffordQJD p (spinEulerD (p + p)) =
        ((p + p : ℕ) : ℂ) • (1 : ComplexClifford (p + p + (p + p))) - spinEulerD (p + p) := sorry

/-- **[BDeSLS20, §5], p. 19**, in the sense of distributions on `ℝ^{4p}`:
`∂_z^J E^J = (1/2p)(2p − β)δ + (2/a_{4p})(2p − β) Fp 1/|z|^{4p} − (2/a_{4p})(2p) Fp z^{†J}z^J/|z|^{4p+2}`,
`∂_z^{†J} E^{†J} = (1/2p)βδ + (2/a_{4p})β Fp 1/|z|^{4p} − (2/a_{4p})(2p) Fp z^J z^{†J}/|z|^{4p+2}`,
whence `∂_z^J E^J + ∂_z^{†J} E^{†J} = δ` (and `∂_z^J E^{†J} + ∂_z^{†J} E^J = 0`). -/
theorem section_5_displays (hp : 0 < p) :
    quatDiracZD p (quatKernelD p) =
        (1 / ((p + p : ℕ) : ℂ)) • lmulD (((p + p : ℕ) : ℂ) • 1 - spinEulerD (p + p)) (deltaD _) +
          (2 / sphereArea (p + p + (p + p)) : ℂ) •
            lmulD (((p + p : ℕ) : ℂ) • 1 - spinEulerD (p + p))
              (distT (p + p + (p + p)) (-((p + p + (p + p) : ℕ) : ℂ))) -
          (2 / sphereArea (p + p + (p + p)) * ((p + p : ℕ) : ℂ) : ℂ) • fpZdZJ p ∧
      quatDiracZDaggerD p (quatKernelDaggerD p) =
        (1 / ((p + p : ℕ) : ℂ)) • lmulD (spinEulerD (p + p)) (deltaD _) +
          (2 / sphereArea (p + p + (p + p)) : ℂ) •
            lmulD (spinEulerD (p + p)) (distT (p + p + (p + p)) (-((p + p + (p + p) : ℕ) : ℂ))) -
          (2 / sphereArea (p + p + (p + p)) * ((p + p : ℕ) : ℂ) : ℂ) • fpZZdJ p ∧
      quatDiracZD p (quatKernelD p) + quatDiracZDaggerD p (quatKernelDaggerD p) = deltaD _ ∧
      quatDiracZD p (quatKernelDaggerD p) + quatDiracZDaggerD p (quatKernelD p) = 0 := sorry

/-- **[BDeSLS20, §5], pp. 19–20**: for the `4 × 4` matrices `D` and `E`, `D Eᵀ = 2δ` and
`2 D D† = Δ_{4p}` (diagonal). -/
theorem section_5_matrices (hp : 0 < p) (i j : Fin 4) (T : CliffordDist (p + p + (p + p))) :
    ∑ k, quatDiracMatrix p i k (quatKernelMatrix p j k) =
        (if i = j then (2 : ℂ) • deltaD _ else 0) ∧
      (2 : ℂ) • ∑ k, quatDiracMatrix p i k (quatDiracMatrixDagger p k j T) =
        if i = j then lapD T else 0 := sorry

/-- **[BDeSLS20, (26)–(27)], p. 20**: for the block-diagonal `D_(z,z^J)` and `E`,
`D_(z,z^J) E = δ` and `4 D_(z,z^J) D_(z,z^J)† = Δ`. -/
theorem equation_26_27 (hp : 0 < p) (i j : Fin 4) (T : CliffordDist (p + p + (p + p))) :
    ∑ k, quatBlockDiracMatrix p i k (quatBlockKernelMatrix p k j) =
        (if i = j then deltaD _ else 0) ∧
      (4 : ℂ) • ∑ k, quatBlockDiracMatrix p i k (quatBlockDiracMatrixDagger p k j T) =
        if i = j then lapD T else 0 := sorry

end Section5

/-- **[BDeSLS20, §5], p. 17, and Definition 1, p. 18**: for `p = q + 1`, the spin element `s_J`
realizes `J_{4p}`, `s_I` realizes `−I_{4p}` (the library's `𝒥`), `J` anticommutes with `I`, and
`s_J s_I` realizes `−K_{4p}`; so quaternionic monogenicity for `s_J` is the printed system
`{∂F = 0, ∂_I F = 0, ∂_J F = 0, ∂_K F = 0}`, equivalently `∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 0`. -/
theorem definition_1 {q : ℕ} (v : EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1))
    (g : EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1) →
      ℂ ⊗[ℝ] EuclideanCliffordAlgebra (q + 1 + q + 1 + (q + 1 + q) + 1))
    (x : EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1)) :
    spinAd (paperJSpin q) (CliffordAlgebra.ι (euclideanQuadraticForm _) v) =
        CliffordAlgebra.ι (euclideanQuadraticForm _) (quaternionicJMap (q + 1) v) ∧
      spinAd (paperJSpin q * sJSpin (q + 1 + q)) (CliffordAlgebra.ι (euclideanQuadraticForm _) v) =
        CliffordAlgebra.ι (euclideanQuadraticForm _) (-(quaternionicKMap (q + 1) v)) ∧
      (IsQuatMonogenicAt (paperJSpin q) g x ↔ hDiracZ g x = 0 ∧ hDiracZDagger g x = 0 ∧
        hDiracZT (paperJSpin q) g x = 0 ∧ hDiracZDaggerT (paperJSpin q) g x = 0) := sorry

/-- **[BDeSLS20, §5], p. 17**: `J_{4p} I_{4p} = −I_{4p} J_{4p}`, and `s_I` realizes `−I_{2n}`. -/
theorem section_5_IJ (p : ℕ) {m : ℕ} (v : EuclideanPoint (m + 1 + m + 1)) :
    quaternionicJMap p * complexI (p + p) = -(complexI (p + p) * quaternionicJMap p) ∧
      spinAd (sJSpin m) (CliffordAlgebra.ι (euclideanQuadraticForm _) v) =
        CliffordAlgebra.ι (euclideanQuadraticForm _) (-(complexI (m + 1) v)) := sorry

/-! ## §6: The Cauchy Integral Formula in the quaternionic case (pp. 20–23) -/

section Section6

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (p + p + (p + p)))

/-- **[BDeSLS20, Lemma 4], p. 21** ([BDeSELS17, Proposition 4], in its abstract model): for `gʳ` of
spinor degree `r`, `gʳ` is quaternionic monogenic iff it is `∂`- and `∂_J`-monogenic; and a sum of
homogeneous parts is quaternionic monogenic iff every part is (p. 20). -/
theorem lemma_4 {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.IsQuaternionicMonogenic F ↔ S.dirac F = 0 ∧ S.twistDirac (twistJ p) F = 0 := sorry

/-- **[BDeSLS20, §6], p. 23** ([BDeSELS17, Proposition 6]): `F = Σ F^r_s` is quaternionic monogenic
iff every symplectic component `F^r_s` is. -/
theorem section_6_cells (F : ℕ → ℕ → M)
    (hF : ∀ s ∈ Finset.range (p + 1), ∀ k ∈ Finset.range (p + 1 - s), S.IsCellValued s k (F s k)) :
    S.IsQuaternionicMonogenic (∑ s ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (p + 1 - s), F s k) ↔
      ∀ s ∈ Finset.range (p + 1), ∀ k ∈ Finset.range (p + 1 - s), S.IsQuaternionicMonogenic (F s k) := sorry

end Section6

local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-- **[BDeSLS20, Definition 2], p. 21**: a block-diagonal `G` is quaternionic monogenic iff
`D_(z,z^J) G = O`; for `G₀ = diag(g, 0, g, 0)` this is the quaternionic monogenicity of `g`. -/
theorem definition_2 (t : 𝕊) (g₁ g₂ g₃ g₄ g : 𝔼 → 𝔸) (x : 𝔼) :
    (IsQuatMatMonogenicAt t g₁ g₂ g₃ g₄ x ↔ IsHMonogenicAt g₁ g₂ x ∧ IsHMonogenicAtT t g₃ g₄ x) ∧
      (IsQuatMatMonogenicAt t g 0 g 0 x ↔ IsQuatMonogenicAt t g x) := sorry

/-- **[BDeSLS20, Proposition 6], p. 22**: for `G` quaternionic monogenic in `Γ⁺` and `C¹` near its
closure, `∫_{∂Γ} 𝐄(v − z) dΣ_(v,v^J) G = c G(X)` in `Γ⁺` (the paper's `(−4)^p`, with its
normalization of `dσ`) and `O` in `Γ⁻`, for any spin element `t` (the paper's `J`: `paperJSpin`). -/
theorem proposition_6 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (t : 𝕊) {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ g₃ g₄ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hg₃ : PartsContDiffOn g₃ U) (hg₄ : PartsContDiffOn g₄ U)
    (hmon : ∀ x ∈ domainInner D, IsQuatMatMonogenicAt t g₁ g₂ g₃ g₄ x) :
    quatMatrixCauchy D t (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) (fun ζ => g₃ (𝔢 ζ))
        (fun ζ => g₄ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then
        ((hermConst n • g₁ Y, hermConst n • g₂ Y), (hermConst n • g₃ Y, hermConst n • g₄ Y))
      else 0 := sorry

/-- **[BDeSLS20, Corollary 1, (28)–(31)], p. 22, and the stronger identities after it**: for `g`
quaternionic monogenic in `Γ⁺` and `C¹` near its closure, `Y ∈ Γ⁺`, the reproducing formulae
(28) `∫ (𝓔 dσ_Z − 𝓔† dσ_{Z†}) g = c g(Y)`, (29) `∫ (𝓔^J dσ_z^J − 𝓔^{†J} dσ_z^{†J}) g = c g(Y)`,
the identities (30) `∫ (𝓔† dσ_Z − 𝓔 dσ_{Z†}) g = 0`, (31) its `J`-counterpart, and the stronger
`∫ 𝓔 dσ_{Z†} g = 0 = ∫ 𝓔† dσ_Z g`, `∫ 𝓔^J dσ_z^{†J} g = 0 = ∫ 𝓔^{†J} dσ_z^J g`. -/
theorem corollary_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (t : 𝕊) {Y : 𝔼}
    (hY : Y ∈ domainInner D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ domainInner D, IsQuatMonogenicAt t g x) :
    (hIntegral D (fun ζ => (hermKernel (𝔢 ζ - Y) * hermSurface D ζ -
        hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) = hermConst n • g Y ∧
      hIntegral D (fun ζ => (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ -
        hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) = 0) ∧
    (hIntegral D (fun ζ => (hermKernelT t (𝔢 ζ - Y) * hermSurfaceT D t ζ -
        hermKernelDaggerT t (𝔢 ζ - Y) * hermSurfaceDaggerT D t ζ) * g (𝔢 ζ)) = hermConst n • g Y ∧
      hIntegral D (fun ζ => (hermKernelDaggerT t (𝔢 ζ - Y) * hermSurfaceT D t ζ -
        hermKernelT t (𝔢 ζ - Y) * hermSurfaceDaggerT D t ζ) * g (𝔢 ζ)) = 0) ∧
    (hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0) ∧
    (hIntegral D (fun ζ => hermKernelT t (𝔢 ζ - Y) * hermSurfaceDaggerT D t ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernelDaggerT t (𝔢 ζ - Y) * hermSurfaceT D t ζ * g (𝔢 ζ)) = 0) := sorry

/-! ## §7: The `osp(4|2)`-monogenic framework (pp. 23–26) -/

section Section7

variable {q : ℕ}

local notation "𝔸q" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (q + 1 + q + 1 + (q + 1 + q) + 1)
local notation "𝔼q" => EuclideanPoint (q + 1 + q + 1 + (q + 1 + q) + 1)
local notation "𝔢q" => euclideanSpaceEquiv (q + 1 + q + 1 + (q + 1 + q) + 1)

/-- **[BDeSLS20, Definition 3], p. 24**: `f` is `osp(4|2)`-monogenic iff it is in the kernel of
`∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}`, `P` and `𝓔`. -/
theorem definition_3 (g : 𝔼q → 𝔸q) (x : 𝔼q) :
    IsOspMonogenicAt g x ↔ (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0 ∧
      hDiracZT (paperJSpin q) g x = 0 ∧ hDiracZDaggerT (paperJSpin q) g x = 0) ∧
        ospP q * g x = 0 ∧ ospE g x = 0 := sorry

/-- **[BDeSLS20, Theorem 1], p. 24**: for `g` `osp(4|2)`-monogenic in `Γ⁺` and `C¹` near its
closure, `Y ∈ Γ⁺`: (32) `∫ (𝓔 dσ_Z − 𝓔† dσ_{Z†}) g = c g(Y)`, (33) its `J`-counterpart,
(34) `∫ 𝓔† dσ_Z g = 0`, (35) `∫ 𝓔^J dσ_z^{†J} g = 0`, and (36), (37): `𝓔` (acting on `Y`) applied
to the kernels of (32), (33) gives vanishing integrals. -/
theorem theorem_1 {D : SmoothDomain (q + 1 + q + 1 + (q + 1 + q) + 1)} {U : Set 𝔼q} {Y : 𝔼q}
    (hY : Y ∈ domainInner D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼q → 𝔸q}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ domainInner D, IsOspMonogenicAt g x) :
    hIntegral D (fun ζ => (hermKernel (𝔢q ζ - Y) * hermSurface D ζ -
        hermKernelDagger (𝔢q ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢q ζ)) =
      hermConst (q + 1 + q) • g Y ∧
    hIntegral D (fun ζ => (hermKernelT (paperJSpin q) (𝔢q ζ - Y) * hermSurfaceT D (paperJSpin q) ζ -
        hermKernelDaggerT (paperJSpin q) (𝔢q ζ - Y) * hermSurfaceDaggerT D (paperJSpin q) ζ) *
          g (𝔢q ζ)) = hermConst (q + 1 + q) • g Y ∧
    hIntegral D (fun ζ => hermKernelDagger (𝔢q ζ - Y) * hermSurface D ζ * g (𝔢q ζ)) = 0 ∧
    hIntegral D (fun ζ => hermKernelT (paperJSpin q) (𝔢q ζ - Y) *
        hermSurfaceDaggerT D (paperJSpin q) ζ * g (𝔢q ζ)) = 0 ∧
    hIntegral D (fun ζ => (ospE (fun Y' => hermKernel (𝔢q ζ - Y')) Y * hermSurface D ζ -
      ospE (fun Y' => hermKernelDagger (𝔢q ζ - Y')) Y * hermSurfaceDagger D ζ) * g (𝔢q ζ)) = 0 ∧
    hIntegral D (fun ζ => (ospE (fun Y' => hermKernelT (paperJSpin q) (𝔢q ζ - Y')) Y *
        hermSurfaceT D (paperJSpin q) ζ -
      ospE (fun Y' => hermKernelDaggerT (paperJSpin q) (𝔢q ζ - Y')) Y *
        hermSurfaceDaggerT D (paperJSpin q) ζ) * g (𝔢q ζ)) = 0 := sorry

/-- **[BDeSLS20, Remark 4], p. 25**: the kernels of (36), (37) off the diagonal:
`𝓔_Y 𝓔(v − Y) = ρ(v, Y) (v − z)`, `𝓔_Y 𝓔†(v − Y) = ρ(v, Y)(v† − z†) + (2/(a ρ^{4p})) z^J`-term,
`𝓔_Y 𝓔^J(v − Y) = ρ(v, Y) J[v − z]`, `𝓔_Y 𝓔^{†J}(v − Y) = ρ(v, Y) J[v† − z†] + …`, with
`ρ(v, Y) = (4p/(a_{4p}|v − z|^{4p+2})) Σₖ (z_{2k−1}v_{2k} − z_{2k}v_{2k−1})` (`ospRadial`). -/
theorem remark_4 (t : spinGroup (euclideanQuadraticForm (q + 1 + q + 1 + (q + 1 + q) + 1)))
    {v Y : 𝔼q} (h : v ≠ Y) :
    ospE (fun Y' => hermKernel (v - Y')) Y = ospRadial q v Y • hermZ (v - Y) ∧
      ospE (fun Y' => hermKernelDagger (v - Y')) Y = ospRadial q v Y • hermZDagger (v - Y) +
        hermRadial (v - Y) • ∑ k, (zC _ (dIdx q k) Y •
          (complexEucGens (q + 1 + q + 1 + (q + 1 + q + 1))).wittDagger (cIdx q k) -
          zC _ (cIdx q k) Y • (complexEucGens (q + 1 + q + 1 + (q + 1 + q + 1))).wittDagger
            (dIdx q k)) ∧
      ospE (fun Y' => hermKernelT t (v - Y')) Y = ospRadial q v Y • cSpinAd t (hermZ (v - Y)) ∧
      ospE (fun Y' => hermKernelDaggerT t (v - Y')) Y =
        ospRadial q v Y • cSpinAd t (hermZDagger (v - Y)) +
          hermRadial (v - Y) • cSpinAd t (∑ k, (zC _ (dIdx q k) Y •
            (complexEucGens (q + 1 + q + 1 + (q + 1 + q + 1))).wittDagger (cIdx q k) -
            zC _ (cIdx q k) Y • (complexEucGens (q + 1 + q + 1 + (q + 1 + q + 1))).wittDagger
              (dIdx q k))) := sorry

/-- **[BDeSLS20, Example 2], p. 26, the part that holds**: for `P f = 0` and `𝓔V = 0`, `H = V f`
is in `Ker P` and `Ker 𝓔`, so it is `osp(4|2)`-monogenic iff quaternionic monogenic. -/
theorem example_2 {V : 𝔼q → ℂ} {x : 𝔼q} (hV : DifferentiableAt ℝ V x) (hE : ospEScalar V x = 0)
    {f : 𝔸q} (hP : ospP q * f = 0) :
    IsOspMonogenicAt (fun y => V y • f) x ↔ IsQuatMonogenicAt (paperJSpin q) (fun y => V y • f) x := sorry

end Section7

/-- **[BDeSLS20, Example 2], p. 26, is false as printed**: for `p = 1`, `V = z₂ ∈ Ker 𝓔` and
`f = 𝔣₁† I ∈ 𝕊¹₁`, `H = V f` is not quaternionic monogenic: `∂_z(z₂𝔣₁†I) = 𝔣₂†𝔣₁†I ≠ 0`. -/
theorem example_2_printed :
    ¬ ∀ V : EuclideanPoint (0 + 1 + 0 + 1 + (0 + 1 + 0) + 1) → ℂ, ContDiff ℝ ⊤ V →
      (∀ x, ospEScalar V x = 0) →
      ∀ f : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (0 + 1 + 0 + 1 + (0 + 1 + 0) + 1),
        (∃ a b : ℂ, f = a • ((complexEucGens (0 + 1 + 0 + 1 + (0 + 1 + 0 + 1))).wittDagger (cIdx 0 0) *
          (complexEucGens (0 + 1 + 0 + 1 + (0 + 1 + 0 + 1))).hermIdem) +
          b • ((complexEucGens (0 + 1 + 0 + 1 + (0 + 1 + 0 + 1))).wittDagger (dIdx 0 0) *
            (complexEucGens (0 + 1 + 0 + 1 + (0 + 1 + 0 + 1))).hermIdem)) → ospP 0 * f = 0 →
        ∀ x, IsQuatMonogenicAt (n := 0 + 1 + 0) (paperJSpin 0) (fun y => V y • f) x := sorry

/-- **[BDeSLS20, §7], p. 24, the literal reading of "trivially `∂_{z†} f^r_r = ∂_z^{†J} f^r_r = 0`"**
(a departure, see the module docstring): for `p = 1`, `f = z̄₁ 𝔣₁† I` is `Ker P`-valued with
`∂_z f = 0 = ∂_z^J f`, yet not quaternionic monogenic. -/
theorem section_7_kerP (x : EuclideanPoint (0 + 1 + 0 + 1 + (0 + 1 + 0) + 1)) :
    ospP 0 * (zbarC (0 + 1 + 0) (cIdx 0 0) x • example2Spinor) = 0 ∧
      hDiracZ (n := 0 + 1 + 0) (fun y => zbarC (0 + 1 + 0) (cIdx 0 0) y • example2Spinor) x = 0 ∧
      hDiracZT (n := 0 + 1 + 0) (paperJSpin 0)
        (fun y => zbarC (0 + 1 + 0) (cIdx 0 0) y • example2Spinor) x = 0 ∧
      ¬ IsQuatMonogenicAt (n := 0 + 1 + 0) (paperJSpin 0)
        (fun y => zbarC (0 + 1 + 0) (cIdx 0 0) y • example2Spinor) x := sorry

end CliffordAnalysis.Comparator.BDeSLS20
