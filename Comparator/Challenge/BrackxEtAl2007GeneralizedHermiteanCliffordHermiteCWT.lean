/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.GeneralizedHermitianWaveletMoments
public import CliffordAnalysis.Hermitian.HermitianWaveletKernels

/-!
# The comparator challenge: [BDeSDeSS07b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2007GeneralizedHermiteanCliffordHermiteCWT.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem MeasureTheory Matrix

open scoped TensorProduct

namespace CliffordAnalysis.Comparator.BDeSDeSS07b

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔚" => schwartzDiracWeyl (n + n)

/-! The Hermitean Clifford setting -/

section Abstract

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R (n + n))

/-- **[BDeSDeSS07b], p. 721**: the Grassmann identities `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ† = 0` and the duality
identities `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ` of the Witt basis. -/
theorem setting_witt (j k : Fin n) :
    S.witt j * S.witt k + S.witt k * S.witt j = 0 ∧
      S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 ∧
      S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 := sorry

/-- **[BDeSDeSS07b], p. 722**: `Z = ½(X + iX|)`, `Z† = −½(X − iX|)`, i.e. `X = Z − Z†`, `X| = −i(Z + Z†)`;
`∂_Z† = ¼(∂_X + i∂_{X|})`, `∂_Z = −¼(∂_X − i∂_{X|})`, i.e. `∂_X = 2(∂_Z† − ∂_Z)`, `∂_{X|} = −2i(∂_Z† + ∂_Z)`. -/
theorem setting_variables :
    S.pos = S.hz - S.hzDagger ∧ S.twistedPos = (-Complex.I) • (S.hz + S.hzDagger) ∧
      S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) := sorry

end Abstract

/-- **[BDeSDeSS07b], p. 722**: `g` is `h`-monogenic, `∂_X g = 0 = ∂_{X|} g`, iff `∂_Z g = 0 = ∂_Z† g`. -/
theorem setting_h_monogenic (g : cliffordSmoothFun (n + n)) :
    (𝒮).dirac g = 0 ∧ (𝒮).twistedDirac g = 0 ↔ (𝒮).hDirac g = 0 ∧ (𝒮).hDiracDagger g = 0 := sorry

/-- **[BDeSDeSS07b], p. 722**: the system `∂_Z g = 0 = ∂_Z† g` is invariant under `Ũ(n)`,
`[∂_Z, L(s)] = 0 = [∂_Z†, L(s)]`, and `U(n)` is isomorphic with `SO_J(2n; ℝ)`. -/
theorem setting_unitary :
    (∀ {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n),
      (𝒮).hDirac * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDirac ∧
        (𝒮).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDiracDagger) ∧
    Nonempty (specialOrthogonalJ (standardComplexStructure n) ≃* unitaryGroup (Fin n) ℂ) := sorry

/-! Generalized Hermitean Clifford–Hermite polynomials -/

/-- **[BDeSDeSS07b], p. 722: the Rodrigues formula** `D_s(∂_Z, ∂_Z†)[e^{−|Z|²/2}P_{k,ℓ}] = H_{s,k,ℓ}e^{−|Z|²/2}P_{k,ℓ}`
for `D_{2p+1}^{(1)} = ∂_Z†Δᵖ`, `D_{2p+1}^{(2)} = ∂_ZΔᵖ`, `D_{2p+2}^{(3)} = ∂_Z∂_Z†Δᵖ`, `D_{2p+2}^{(4)} = ∂_Z†∂_ZΔᵖ`, the only
products of `∂_Z`, `∂_Z†` by `∂_Z² = 0 = ∂_Z†²` and `Δ = 4(∂_Z∂_Z† + ∂_Z†∂_Z)`. -/
theorem rodrigues {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ) :
    ((𝒮).hDirac * (𝒮).hDirac = 0 ∧ (𝒮).hDiracDagger * (𝒮).hDiracDagger = 0 ∧
      (𝒮).laplacian = (4 : ℂ) • ((𝒮).hDirac * (𝒮).hDiracDagger + (𝒮).hDiracDagger * (𝒮).hDirac)) ∧
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ P) = gaussianMulC _ ((𝒮).ghcOdd₁ k ℓ p P) ∧
      ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ P) = gaussianMulC _ ((𝒮).ghcOdd₂ k ℓ p P) ∧
      ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ P) =
        gaussianMulC _ ((𝒮).ghcEven₁ k ℓ p P) ∧
      ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ P) =
        gaussianMulC _ ((𝒮).ghcEven₂ k ℓ p P) := sorry

/-- **[BDeSDeSS07b], p. 722: the odd degree polynomials**
`H_{2p+1,k,ℓ}^{(1)} = (−1)^{p−1}2^{p−1}p! Z L_p^{n+k+ℓ}(½|Z|²)`, `H_{2p+1,k,ℓ}^{(2)} = (−1)^{p−1}2^{p−1}p! Z† L_p^{n+k+ℓ}(½|Z|²)`. -/
theorem polynomials_odd (k ℓ p : ℕ) :
    ghcPoly₁ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hz ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) ∧
    ghcPoly₂ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hzDagger ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) := sorry

/-- **[BDeSDeSS07b], p. 722: the even degree polynomials**
`H_{2p+2,k,ℓ}^{(3)} = (−1)^{p−1}2^{p−1}p!((β + k)L_p^{n+k+ℓ}(½|Z|²) − ½Z†Z L_p^{n+k+ℓ+1}(½|Z|²))`,
`H_{2p+2,k,ℓ}^{(4)} = (−1)^{p−1}2^{p−1}p!((n − β + ℓ)L_p^{n+k+ℓ}(½|Z|²) − ½ZZ† L_p^{n+k+ℓ+1}(½|Z|²))`, `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`. -/
theorem polynomials_even (k ℓ p : ℕ) :
    ghcPoly₃ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n))))
          ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hz ((𝒮).radOp (lagC ((n + k + ℓ : ℕ) + 1) p) (smoothOneC (n + n))))) ∧
    ghcPoly₄ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
          (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n)))) -
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (lagC ((n + k + ℓ : ℕ) + 1) p) (smoothOneC (n + n))))) := sorry

/-- **[BDeSDeSS07b], p. 722**: the odd degree polynomials are mutually adjoint, `(H_{2p+1,k,ℓ}^{(1)})† = H_{2p+1,k,ℓ}^{(2)}`,
and the even degree ones self-adjoint, `(H_{2p+2,k,ℓ}^{(3)})† = H_{2p+2,k,ℓ}^{(3)}`, `(H_{2p+2,k,ℓ}^{(4)})† = H_{2p+2,k,ℓ}^{(4)}`. -/
theorem polynomials_adjoint (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (ghcPoly₁ n k ℓ p ξ) = ghcPoly₂ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₃ n k ℓ p ξ) = ghcPoly₃ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₄ n k ℓ p ξ) = ghcPoly₄ n k ℓ p ξ := sorry

/-- **[BDeSDeSS07b], p. 723: the refinement**
`(−1)^{p+1}/2 H_{2p+1,k+ℓ}(X) = H_{2p+1,k,ℓ}^{(1)} − H_{2p+1,k,ℓ}^{(2)}`, `i(−1)^{p+1}/2 H_{2p+1,k+ℓ}(X|) = H_{2p+1,k,ℓ}^{(1)} + H_{2p+1,k,ℓ}^{(2)}`. -/
theorem refinement (k ℓ p : ℕ) :
    ghcPoly₁ n k ℓ p - ghcPoly₂ n k ℓ p =
      ((-1 : ℂ) ^ (p + 1) / 2) • (𝒮).gchpOdd (n + k + ℓ) p (smoothOneC (n + n)) ∧
    ghcPoly₁ n k ℓ p + ghcPoly₂ n k ℓ p =
      ((-1 : ℂ) ^ (p + 1) * Complex.I / 2) • (𝒮).gchpOddTw (n + k + ℓ) p (smoothOneC (n + n)) := sorry

/-- **[BDeSDeSS07b], p. 723: the orthogonality relations**
`∫ e^{−|Z|²/2}(H_{2p+1,k,ℓ}^{(i)}P_{k,ℓ})†H_{2q+1,k,ℓ}^{(j)}P̃_{k,ℓ} dV = 0` where either `i ≠ j` or `p ≠ q`, for `n ≥ 1` and
`P_{k,ℓ} = Q₁ + iQ₂`, `P̃_{k,ℓ} = R₁ + iR₂` homogeneous of degree `k + ℓ`. -/
theorem orthogonality (hn : 0 < n) {Q₁ Q₂ R₁ R₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}
    (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ))
    (hR₁ : R₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hR₂ : R₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ))
    (p q : ℕ) :
    (p ≠ q → ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul (cliffordDagger (n + n)
      ((𝒮).ghcOdd₁ k ℓ p (realizeC Q₁ Q₂) ξ)) ((𝒮).ghcOdd₁ k ℓ q (realizeC R₁ R₂) ξ) = 0) ∧
    (p ≠ q → ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul (cliffordDagger (n + n)
      ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂) ξ)) ((𝒮).ghcOdd₂ k ℓ q (realizeC R₁ R₂) ξ) = 0) ∧
    ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul (cliffordDagger (n + n)
      ((𝒮).ghcOdd₁ k ℓ p (realizeC Q₁ Q₂) ξ)) ((𝒮).ghcOdd₂ k ℓ q (realizeC R₁ R₂) ξ) = 0 ∧
    ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul (cliffordDagger (n + n)
      ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂) ξ)) ((𝒮).ghcOdd₁ k ℓ q (realizeC R₁ R₂) ξ) = 0 := sorry

/-! Generalized Hermitean Clifford–Hermite wavelet kernels -/

section Wavelets

variable {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}
  (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
  (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂)
include hQ₁ hQ₁m hQ₂ hQ₂m

/-- **[BDeSDeSS07b], p. 723: the mother wavelets**
`ψ_{2p+1,k,ℓ}^{(1)} = ∂_Z†Δᵖ[e^{−|Z|²/2}P_{k,ℓ}] = e^{−|Z|²/2}H_{2p+1,k,ℓ}^{(1)}P_{k,ℓ}`,
`ψ_{2p+1,k,ℓ}^{(2)} = ∂_ZΔᵖ[e^{−|Z|²/2}P_{k,ℓ}] = e^{−|Z|²/2}H_{2p+1,k,ℓ}^{(2)}P_{k,ℓ}`, `P_{k,ℓ} = Q₁ + iQ₂`. -/
theorem mother_wavelets (hP : (𝒮).IsHSphericalMonogenic (realizeC Q₁ Q₂) k ℓ) (p : ℕ) :
    ghcWavelet₁ Q₁ Q₂ k ℓ p = ((𝔚).hDiracDagger * (𝔚).laplacian ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      ghcWavelet₂ Q₁ Q₂ k ℓ p = ((𝔚).hDirac * (𝔚).laplacian ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      toSmoothC (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) = gaussianMulC _ (realizeC Q₁ Q₂) ∧
      toSmoothC (ghcWavelet₁ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcOdd₁ k ℓ p (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₂ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂)) := sorry

/-- **[BDeSDeSS07b], p. 723**: the mother wavelet `ψ_{2p+1,k,ℓ}^{(1)}` is integrable and square integrable and has zero
momentum, `∫ ψ_{2p+1,k,ℓ}^{(1)} dV = 0`. -/
theorem zero_momentum (p : ℕ) :
    Integrable (fun x => ghcWavelet₁ Q₁ Q₂ k ℓ p x) ∧ MemLp (fun x => ghcWavelet₁ Q₁ Q₂ k ℓ p x) 2 ∧
      ∫ x, ghcWavelet₁ Q₁ Q₂ k ℓ p x = 0 := sorry

/-- **[BDeSDeSS07b], p. 723: the moments of the building blocks** `∫ (B^{(i)}_{s,k′,ℓ′})†ψ_{2p+1,k,ℓ}^{(1)} dV = 0` for
`B^{(1)} = (Z†Z)ˢP_{k′,ℓ′}`, `B^{(2)} = (ZZ†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ < 2p + 1` and `B^{(3)} = Z(Z†Z)ˢP_{k′,ℓ′}`,
`B^{(4)} = Z†(ZZ†)ˢP_{k′,ℓ′}` with `2s + 1 + k′ + ℓ′ < 2p + 1`, `P_{k′,ℓ′}` of degree `≤ k′ + ℓ′`. -/
theorem building_block_moments (p s : ℕ) {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : PolyLE f d) :
    (2 * s + d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((((𝒮).hzDagger * (𝒮).hz) ^ s) f x))
      (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
    (2 * s + d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((((𝒮).hz * (𝒮).hzDagger) ^ s) f x))
      (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
    (2 * s + 1 + d < 2 * p + 1 → ∫ x, cliffordCoordMul
      (cliffordDagger (n + n) (((𝒮).hz * ((𝒮).hzDagger * (𝒮).hz) ^ s) f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
    (2 * s + 1 + d < 2 * p + 1 → ∫ x, cliffordCoordMul
      (cliffordDagger (n + n) (((𝒮).hzDagger * ((𝒮).hz * (𝒮).hzDagger) ^ s) f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) := sorry

/-- **[BDeSDeSS07b], pp. 723–724: the vanishing moments** `∫ (P_q(Z, Z†))†ψ_{2p+1,k,ℓ}^{(1)} dV = 0` for any polynomial
`P_q` of degree `q < 2p + 1` (and the same for `ψ_{2p+1,k,ℓ}^{(2)}`). -/
theorem vanishing_moments (p : ℕ) {f : cliffordSmoothFun (n + n)} {q : ℕ} (hf : PolyLE f q) (hq : q < 2 * p + 1) :
    ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₂ Q₁ Q₂ k ℓ p x) = 0 := sorry

/-- **[BDeSDeSS07b], p. 724: the mother wavelet in frequency space**
`F[ψ_{2p+1,k,ℓ}^{(1)}](W, W†) = (−1)^{p+k+ℓ}(i^{k+ℓ+1}/2) W|W|^{2p}e^{−|W|²/2}P_{k,ℓ}(W, W†)`, `n ≥ 1`. -/
theorem fourier_mother_wavelet (hn : 0 < n) (p : ℕ) :
    unitaryFourier _ _ (ghcWavelet₁ Q₁ Q₂ k ℓ p) = ((-1 : ℂ) ^ (p + k + ℓ) * Complex.I ^ (k + ℓ + 1) / 2) •
      (𝔚).hz (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) := sorry

/-- **[BDeSDeSS07b], p. 724: the isometry** of the generalized Hermitean Clifford–Hermite CWT of the first type, for
`n ≥ 1` and a scalar Schwartz signal `g`: the admissibility condition (`|F[ψ](u)|²/|u|^{2n}` integrable) and
`∫_{Ũ(n)} ∫ ∫₀^∞ |G(a, B, s)|² da/a^{2n+1} dV(B) ds = C_ψ ∫ |g|² dV`. -/
theorem isometry (hn : 0 < n) (p : ℕ) {g : CliffordSchwartz (n + n)} (hg : IsScalarSignal g) :
    Integrable (fun u : EuclideanSpace ℝ (Fin (n + n)) =>
      ‖FourierTransform.fourier (ghcWavelet₁ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) g a b s‖ ^ 2)) ∂unitarySpinHaar n =
      ENNReal.ofReal (cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) * ∫ x, ‖g x‖ ^ 2) := sorry

end Wavelets

/-- **[BDeSDeSS07b], p. 723: the building blocks**: any polynomial of degree `q` in `(z₁, …, z_n, z₁^c, …, z_n^c)` is a linear
combination of `B^{(1)}_{s,k′,ℓ′} = (Z†Z)ˢP_{k′,ℓ′}`, `B^{(2)}_{s,k′,ℓ′} = (ZZ†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ ≤ q` and
`B^{(3)}_{s,k′,ℓ′} = Z(Z†Z)ˢP_{k′,ℓ′}`, `B^{(4)}_{s,k′,ℓ′} = Z†(ZZ†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ < q`, `P_{k′,ℓ′}` Hermitean
spherical monogenics (`hermBuildingBlocks n q`). -/
theorem building_blocks (q : ℕ) :
    (⨆ (a : ℕ) (b : ℕ) (_ : a + b ≤ q), hPolyHom _ n (a : ℤ) (b : ℤ)) ≤ hermBuildingBlocks n q := sorry

/-- **[BDeSDeSS07b], p. 724: the standard Fourier transform in the Hermitean variables**: `⟨U, X⟩ = 2Re(W, Z)`,
`(W, Z) = ½∑ⱼ w̄ⱼzⱼ`, and `iⁿ/(4π)ⁿ (−2i)ⁿ = 1/(2π)ⁿ`, `dZ ∧ dZ† = (−2i)ⁿ dV`. -/
theorem fourier_hermitean (u x : EuclideanSpace ℝ (Fin (n + n))) :
    2 * ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (zAt u j) * zAt x j).re = inner ℝ u x ∧
      Complex.I ^ n / (4 * (Real.pi : ℂ)) ^ n * (-2 * Complex.I) ^ n = 1 / (2 * (Real.pi : ℂ)) ^ n := sorry

/-- **(1)** [BDeSDeSS07b], p. 724: the wavelet kernels `ψ^{a,B,s}(Z) = a^{−n} s ψ(s̄(Z − B)s/a) s̄` in frequency space,
`F[ψ^{a,B,s}](W) = aⁿ e^{−2iRe(W,B)} s F[ψ](a s̄Ws) s̄`, `a > 0`. -/
theorem equation_1 (ψ : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + n))) (s : spinGroup (euclideanQuadraticForm (n + n)))
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ = Complex.exp (-(Complex.I * inner ℝ ξ b)) •
      ((a ^ n : ℝ) • cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))) := sorry

/-- **[BDeSDeSS07b], p. 724: the CWT** `G(a, B, s) = ∫ (ψ^{a,B,s})† g dV` and in frequency space
`G(a, B, s) = aⁿ s (2π)ⁿ F[(F[ψ](a s̄Ws))† s̄ F[g](W)](−B)`, here with `cliffordHat = (2π)ⁿF`. -/
theorem cwt (ψ g : CliffordSchwartz (n + n)) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n)))
    (s : spinGroup (euclideanQuadraticForm (n + n))) :
    cliffordSpinWaveletTransform ψ g a b s = ∫ x, cliffordPairingC (n + n) (cliffordSpinWaveletFamily ψ a b s x) (g x) ∧
      cliffordSpinWaveletTransform ψ g a b s = ((a ^ n / (2 * Real.pi) ^ (n + n) : ℝ)) • cliffordHat (fun ξ =>
        cliffordCoordMul (cliffordSpinConj s (cliffordDagger (n + n) (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
          (cliffordHat g ξ)) (-b) := sorry

end CliffordAnalysis.Comparator.BDeSDeSS07b
