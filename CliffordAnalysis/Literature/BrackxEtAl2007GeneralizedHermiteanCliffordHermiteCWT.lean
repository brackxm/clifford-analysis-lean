/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.GeneralizedHermitianWaveletMoments
public import CliffordAnalysis.Hermitian.HermitianWaveletKernels

/-!
# [BDeSDeSS07b]: The generalized Hermitean Clifford–Hermite continuous wavelet transform

F. Brackx, H. De Schepper, N. De Schepper and F. Sommen, "The generalized Hermitean Clifford–Hermite continuous
wavelet transform," in T. E. Simos, G. Psihoyios and Ch. Tsitouras (eds.), *Numerical Analysis and Applied
Mathematics* (ICNAAM 2007), AIP Conference Proceedings 936 (2007), 721–725, DOI 10.1063/1.2790253. Read in full on
the published pages (the corpus scan); the docstrings give its pages. A short announcement of results proved in
[BDeSDeSS09]; its displays are unnumbered except the wavelet kernels (1), and are cited by page.

The setting is that of [BDeSDeSS09] (`Literature/BrackxEtAl2009GeneralizedHermiteanCliffordHermite.lean`): the
Witt basis, `z`, `z†`, `∂_z`, `∂_z†` of the Dirac–Weyl system `smoothDiracWeylC (n + n)` of the smooth
`ℂ_{2n}`-valued functions and `schwartzDiracWeyl (n + n)` of `𝓢(ℝ^{2n}; ℂ_{2n})`; the four types `H_{s,k,ℓ}` as the
multiplication operators `ghcOdd₁ k ℓ p`, `ghcOdd₂`, `ghcEven₁`, `ghcEven₂`, the polynomials their values on `1`
(`ghcPoly₁ n k ℓ p`, …), `H_{s,k,ℓ}P` their values on `P`; the Euclidean `H_{2p+1,k+ℓ}(X)`, `H_{2p+1,k+ℓ}(X|)` are
`gchpOdd`, `gchpOddTw`; the mother wavelets `ghcWavelet₁`, `ghcWavelet₂` on `P_{k,ℓ} = Q₁ + iQ₂`.

Where the formal statement departs from the paper:

* p. 722, the polynomials `H_{s,k,ℓ}`, which the Rodrigues formula defines through `H_{s,k,ℓ}P_{k,ℓ}`, are defined by
  their closed forms and the Rodrigues formula is proved for every `h`-spherical monogenic `P_{k,ℓ}`, as in
  [BDeSDeSS09]; the polynomials are stated on the constant `1`; "mutually adjoint", "self-adjoint" are read
  for the Hermitean conjugation of the values (`(H^{(1)})† = H^{(2)}`, …); "invariant under `U(n)`" is the
  commutation of `∂_z`, `∂_z†` with `L(s)`, `s ∈ Ũ(n)`, and "`U(n)` isomorphic with `SO_J(2n; ℝ)`" is the group
  isomorphism `A = [[B, C], [−C, B]] ↦ B + iC` for the standard `J`;
* p. 723, the orthogonality relations are stated for `n ≥ 1` and any `P_{k,ℓ} = Q₁ + iQ₂`,
  `P̃_{k,ℓ} = R₁ + iR₂` homogeneous of degree `k + ℓ` (`h`-monogenicity is not needed), `H^{(i)}P` the pointwise
  product;
* pp. 723–724, the mother wavelets are Schwartz functions on `P_{k,ℓ} = Q₁ + iQ₂`, `Q₁`, `Q₂` real Clifford
  polynomials homogeneous of degree `k + ℓ` and monogenic, as in [BDeSDeSS09];
* p. 723, the building blocks: "a polynomial of degree `q` in `(z₁, …, z_n^c)`" is an element of
  `⨆_{a+b ≤ q} P_{a,b}` of the `ℂ_{2n}`-valued polynomials in `z`, `z^c` (`HermPoly n`), the blocks
  `hermBuildingBlocks n q`; in the moments "`∫ (B^{(i)})†ψ = 0` for `s ≤ p` when `i = 1, 2` and `s < p` when
  `i = 3, 4`" the ranges of `s` are read with the degree bounds of the blocks, `2s + k′ + ℓ′ ≤ q < 2p + 1`
  (resp. `<`), which imply them, and `P_{k′,ℓ′}` is any polynomial of degree `≤ k′ + ℓ′` (`PolyLE`);
* p. 724, the Fourier transform in the Hermitean variables is stated through its constants, `⟨U, X⟩ = 2Re(W, Z)`
  and `iⁿ/(4π)ⁿ(−2i)ⁿ = (2π)^{−n}`; `F[ψ]` is the unitary Fourier transform (`unitaryFourier`), `W` the frequency
  vector `z` of the Schwartz system, `F[ψ](W) = c W|W|^{2p}e^{−|W|²/2}P(W)` in operator form;
* p. 724, (1) and the CWT: the kernels and the transform are those of [BS01, §4] (`cliffordSpinWaveletFamily`,
  `cliffordSpinWaveletTransform`) for any spin element `s`, `B` the vector `b ∈ ℝ^{2n}` (`2Re(W, B) = ⟨U, b⟩`), and
  the Fourier rules are stated in the source's Fourier transform `cliffordHat = (2π)ⁿF`, in which the printed
  factor `(2π)ⁿ` of the frequency form of `G` reads `(2π)^{−2n}`;
* p. 724, the isometry is stated for scalar Schwartz signals with the Haar measure `ds` of `Ũ(n)`
  (`unitarySpinHaar n`), `dB` read as `dV(B)`, and the admissibility condition as the integrability of
  `|F[ψ](u)|²/|u|^{2n}`, as in [BDeSDeSS09].

This file is [BDeSDeSS07b]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem MeasureTheory Matrix

open scoped TensorProduct

namespace CliffordAnalysis.BDeSDeSS07b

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
      S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 :=
  ⟨S.witt_anticomm j k, S.wittDagger_anticomm j k, S.witt_mul_wittDagger_add j k⟩

/-- **[BDeSDeSS07b], p. 722**: `Z = ½(X + iX|)`, `Z† = −½(X − iX|)`, i.e. `X = Z − Z†`, `X| = −i(Z + Z†)`;
`∂_Z† = ¼(∂_X + i∂_{X|})`, `∂_Z = −¼(∂_X − i∂_{X|})`, i.e. `∂_X = 2(∂_Z† − ∂_Z)`, `∂_{X|} = −2i(∂_Z† + ∂_Z)`. -/
theorem setting_variables :
    S.pos = S.hz - S.hzDagger ∧ S.twistedPos = (-Complex.I) • (S.hz + S.hzDagger) ∧
      S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) :=
  ⟨S.pos_eq, S.twistedPos_eq, S.dirac_eq, S.twistedDirac_eq⟩

end Abstract

/-- **[BDeSDeSS07b], p. 722**: `g` is `h`-monogenic, `∂_X g = 0 = ∂_{X|} g`, iff `∂_Z g = 0 = ∂_Z† g`. -/
theorem setting_h_monogenic (g : cliffordSmoothFun (n + n)) :
    (𝒮).dirac g = 0 ∧ (𝒮).twistedDirac g = 0 ↔ (𝒮).hDirac g = 0 ∧ (𝒮).hDiracDagger g = 0 :=
  dirac_twistedDirac_eq_zero_iff (S := smoothDiracWeylC (n + n)) g

/-- **[BDeSDeSS07b], p. 722**: the system `∂_Z g = 0 = ∂_Z† g` is invariant under `Ũ(n)`,
`[∂_Z, L(s)] = 0 = [∂_Z†, L(s)]`, and `U(n)` is isomorphic with `SO_J(2n; ℝ)`. -/
theorem setting_unitary :
    (∀ {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n),
      (𝒮).hDirac * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDirac ∧
        (𝒮).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDiracDagger) ∧
    Nonempty (specialOrthogonalJ (standardComplexStructure n) ≃* unitaryGroup (Fin n) ℂ) :=
  ⟨fun hs => ⟨hDirac_comm_smoothSpinL hs, hDiracDagger_comm_smoothSpinL hs⟩, ⟨specialOrthogonalJEquivUnitary⟩⟩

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
        gaussianMulC _ ((𝒮).ghcEven₂ k ℓ p P) :=
  ⟨⟨(𝒮).hDirac_mul_hDirac, (𝒮).hDiracDagger_mul_hDiracDagger, (𝒮).laplacian_eq⟩, ghc_rodrigues_gaussian hP p⟩

/-- **[BDeSDeSS07b], p. 722: the odd degree polynomials**
`H_{2p+1,k,ℓ}^{(1)} = (−1)^{p−1}2^{p−1}p! Z L_p^{n+k+ℓ}(½|Z|²)`, `H_{2p+1,k,ℓ}^{(2)} = (−1)^{p−1}2^{p−1}p! Z† L_p^{n+k+ℓ}(½|Z|²)`. -/
theorem polynomials_odd (k ℓ p : ℕ) :
    ghcPoly₁ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hz ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) ∧
    ghcPoly₂ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hzDagger ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) :=
  ghc_proposition_2 (𝒮) k ℓ p _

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
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (lagC ((n + k + ℓ : ℕ) + 1) p) (smoothOneC (n + n))))) :=
  ghc_proposition_6 (𝒮) k ℓ p _

/-- **[BDeSDeSS07b], p. 722**: the odd degree polynomials are mutually adjoint, `(H_{2p+1,k,ℓ}^{(1)})† = H_{2p+1,k,ℓ}^{(2)}`,
and the even degree ones self-adjoint, `(H_{2p+2,k,ℓ}^{(3)})† = H_{2p+2,k,ℓ}^{(3)}`, `(H_{2p+2,k,ℓ}^{(4)})† = H_{2p+2,k,ℓ}^{(4)}`. -/
theorem polynomials_adjoint (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (ghcPoly₁ n k ℓ p ξ) = ghcPoly₂ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₃ n k ℓ p ξ) = ghcPoly₃ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₄ n k ℓ p ξ) = ghcPoly₄ n k ℓ p ξ :=
  ⟨(cliffordDagger_ghcPoly_odd k ℓ p ξ).1, (cliffordDagger_ghcPoly_even k ℓ p ξ).1,
    (cliffordDagger_ghcPoly_even k ℓ p ξ).2⟩

/-- **[BDeSDeSS07b], p. 723: the refinement**
`(−1)^{p+1}/2 H_{2p+1,k+ℓ}(X) = H_{2p+1,k,ℓ}^{(1)} − H_{2p+1,k,ℓ}^{(2)}`, `i(−1)^{p+1}/2 H_{2p+1,k+ℓ}(X|) = H_{2p+1,k,ℓ}^{(1)} + H_{2p+1,k,ℓ}^{(2)}`. -/
theorem refinement (k ℓ p : ℕ) :
    ghcPoly₁ n k ℓ p - ghcPoly₂ n k ℓ p =
      ((-1 : ℂ) ^ (p + 1) / 2) • (𝒮).gchpOdd (n + k + ℓ) p (smoothOneC (n + n)) ∧
    ghcPoly₁ n k ℓ p + ghcPoly₂ n k ℓ p =
      ((-1 : ℂ) ^ (p + 1) * Complex.I / 2) • (𝒮).gchpOddTw (n + k + ℓ) p (smoothOneC (n + n)) :=
  ⟨(ghc_proposition_3 (𝒮) k ℓ p _).1, (ghc_proposition_3 (𝒮) k ℓ p _).2.1⟩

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
      ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂) ξ)) ((𝒮).ghcOdd₁ k ℓ q (realizeC R₁ R₂) ξ) = 0 :=
  integral_ghcOdd_orthogonal hn hQ₁ hQ₂ hR₁ hR₂ p q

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
      toSmoothC (ghcWavelet₂ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂)) :=
  ⟨rfl, rfl, toSmoothC_gaussRealize hQ₁ hQ₁m hQ₂ hQ₂m, (toSmoothC_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m hP p).1,
    (toSmoothC_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m hP p).2.1⟩

/-- **[BDeSDeSS07b], p. 723**: the mother wavelet `ψ_{2p+1,k,ℓ}^{(1)}` is integrable and square integrable and has zero
momentum, `∫ ψ_{2p+1,k,ℓ}^{(1)} dV = 0`. -/
theorem zero_momentum (p : ℕ) :
    Integrable (fun x => ghcWavelet₁ Q₁ Q₂ k ℓ p x) ∧ MemLp (fun x => ghcWavelet₁ Q₁ Q₂ k ℓ p x) 2 ∧
      ∫ x, ghcWavelet₁ Q₁ Q₂ k ℓ p x = 0 :=
  ⟨(ghcWavelet₁ Q₁ Q₂ k ℓ p).integrable, (ghcWavelet₁ Q₁ Q₂ k ℓ p).memLp 2,
    (integral_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m p).1⟩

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
      (cliffordDagger (n + n) (((𝒮).hzDagger * ((𝒮).hz * (𝒮).hzDagger) ^ s) f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) :=
  integral_buildingBlock_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m p s hf

/-- **[BDeSDeSS07b], pp. 723–724: the vanishing moments** `∫ (P_q(Z, Z†))†ψ_{2p+1,k,ℓ}^{(1)} dV = 0` for any polynomial
`P_q` of degree `q < 2p + 1` (and the same for `ψ_{2p+1,k,ℓ}^{(2)}`). -/
theorem vanishing_moments (p : ℕ) {f : cliffordSmoothFun (n + n)} {q : ℕ} (hf : PolyLE f q) (hq : q < 2 * p + 1) :
    ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₂ Q₁ Q₂ k ℓ p x) = 0 :=
  ⟨(integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p hf).1 hq, (integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p hf).2.1 hq⟩

/-- **[BDeSDeSS07b], p. 724: the mother wavelet in frequency space**
`F[ψ_{2p+1,k,ℓ}^{(1)}](W, W†) = (−1)^{p+k+ℓ}(i^{k+ℓ+1}/2) W|W|^{2p}e^{−|W|²/2}P_{k,ℓ}(W, W†)`, `n ≥ 1`. -/
theorem fourier_mother_wavelet (hn : 0 < n) (p : ℕ) :
    unitaryFourier _ _ (ghcWavelet₁ Q₁ Q₂ k ℓ p) = ((-1 : ℂ) ^ (p + k + ℓ) * Complex.I ^ (k + ℓ + 1) / 2) •
      (𝔚).hz (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) := by
  have h := unitaryFourier_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m hn p
  rw [← h.2.2.2.2]; exact h.1

/-- **[BDeSDeSS07b], p. 724: the isometry** of the generalized Hermitean Clifford–Hermite CWT of the first type, for
`n ≥ 1` and a scalar Schwartz signal `g`: the admissibility condition (`|F[ψ](u)|²/|u|^{2n}` integrable) and
`∫_{Ũ(n)} ∫ ∫₀^∞ |G(a, B, s)|² da/a^{2n+1} dV(B) ds = C_ψ ∫ |g|² dV`. -/
theorem isometry (hn : 0 < n) (p : ℕ) {g : CliffordSchwartz (n + n)} (hg : IsScalarSignal g) :
    Integrable (fun u : EuclideanSpace ℝ (Fin (n + n)) =>
      ‖FourierTransform.fourier (ghcWavelet₁ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) g a b s‖ ^ 2)) ∂unitarySpinHaar n =
      ENNReal.ofReal (cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) * ∫ x, ‖g x‖ ^ 2) :=
  ⟨(ghcWavelet_admissibility hQ₁ hQ₁m hQ₂ hQ₂m hn p).1.1, lintegral_norm_sq_scalar_cliffordSpinWaveletTransform hn
    (ghcWavelet_admissibility hQ₁ hQ₁m hQ₂ hQ₂m hn p).1.1 hg⟩

end Wavelets

/-- **[BDeSDeSS07b], p. 723: the building blocks**: any polynomial of degree `q` in `(z₁, …, z_n, z₁^c, …, z_n^c)` is a linear
combination of `B^{(1)}_{s,k′,ℓ′} = (Z†Z)ˢP_{k′,ℓ′}`, `B^{(2)}_{s,k′,ℓ′} = (ZZ†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ ≤ q` and
`B^{(3)}_{s,k′,ℓ′} = Z(Z†Z)ˢP_{k′,ℓ′}`, `B^{(4)}_{s,k′,ℓ′} = Z†(ZZ†)ˢP_{k′,ℓ′}` with `2s + k′ + ℓ′ < q`, `P_{k′,ℓ′}` Hermitean
spherical monogenics (`hermBuildingBlocks n q`). -/
theorem building_blocks (q : ℕ) :
    (⨆ (a : ℕ) (b : ℕ) (_ : a + b ≤ q), hPolyHom _ n (a : ℤ) (b : ℤ)) ≤ hermBuildingBlocks n q :=
  hermPoly_le_hermBuildingBlocks q

/-- **[BDeSDeSS07b], p. 724: the standard Fourier transform in the Hermitean variables**: `⟨U, X⟩ = 2Re(W, Z)`,
`(W, Z) = ½∑ⱼ w̄ⱼzⱼ`, and `iⁿ/(4π)ⁿ (−2i)ⁿ = 1/(2π)ⁿ`, `dZ ∧ dZ† = (−2i)ⁿ dV`. -/
theorem fourier_hermitean (u x : EuclideanSpace ℝ (Fin (n + n))) :
    2 * ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (zAt u j) * zAt x j).re = inner ℝ u x ∧
      Complex.I ^ n / (4 * (Real.pi : ℂ)) ^ n * (-2 * Complex.I) ^ n = 1 / (2 * (Real.pi : ℂ)) ^ n :=
  ⟨re_sum_conj_zAt_mul_zAt u x, fourier_hermitean_constant⟩

/-- **(1)** [BDeSDeSS07b], p. 724: the wavelet kernels `ψ^{a,B,s}(Z) = a^{−n} s ψ(s̄(Z − B)s/a) s̄` in frequency space,
`F[ψ^{a,B,s}](W) = aⁿ e^{−2iRe(W,B)} s F[ψ](a s̄Ws) s̄`, `a > 0`. -/
theorem equation_1 (ψ : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + n))) (s : spinGroup (euclideanQuadraticForm (n + n)))
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ = Complex.exp (-(Complex.I * inner ℝ ξ b)) •
      ((a ^ n : ℝ) • cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))) :=
  cliffordHat_cliffordSpinWaveletFamily_herm ψ ha b s ξ

/-- **[BDeSDeSS07b], p. 724: the CWT** `G(a, B, s) = ∫ (ψ^{a,B,s})† g dV` and in frequency space
`G(a, B, s) = aⁿ s (2π)ⁿ F[(F[ψ](a s̄Ws))† s̄ F[g](W)](−B)`, here with `cliffordHat = (2π)ⁿF`. -/
theorem cwt (ψ g : CliffordSchwartz (n + n)) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n)))
    (s : spinGroup (euclideanQuadraticForm (n + n))) :
    cliffordSpinWaveletTransform ψ g a b s = ∫ x, cliffordPairingC (n + n) (cliffordSpinWaveletFamily ψ a b s x) (g x) ∧
      cliffordSpinWaveletTransform ψ g a b s = ((a ^ n / (2 * Real.pi) ^ (n + n) : ℝ)) • cliffordHat (fun ξ =>
        cliffordCoordMul (cliffordSpinConj s (cliffordDagger (n + n) (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
          (cliffordHat g ξ)) (-b) :=
  ⟨rfl, cliffordSpinWaveletTransform_eq_cliffordHat_herm ψ g ha b s⟩

end CliffordAnalysis.BDeSDeSS07b
