/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.GeneralizedCliffordHermite
public import CliffordAnalysis.Hermitian.HermitianCliffordHermiteWavelets

/-!
# The generalized Hermitean Clifford–Hermite mother wavelets

[BDeSDeSS09, §§5, 7, 8]: a Hermitean inner spherical monogenic `P_{k,ℓ}` is a `ℂ_{2n}`-valued polynomial,
`P = Q₁ + i Q₂` with `Q₁`, `Q₂` real Clifford polynomials (`realizeC`); when `P` is homogeneous of degree
`k + ℓ` and monogenic, so are `Q₁` and `Q₂` (`∂_X` is real). Then:

* `gaussRealize` — `e^{−|X|²/2} P` in `𝓢(ℝ^{2n}; ℂ_{2n})` (`toSmoothC_gaussRealize`), and its Fourier
  transform `F[e^{−|X|²/2}P] = (−i)^{k+ℓ} e^{−|X|²/2}P` (`unitaryFourier_gaussRealize`), from the
  generalized Clifford–Hermite wavelets of [BS01b] at order `0`;
* `ghcWavelet₁`, …, `ghcWavelet₄` — the mother wavelets `ψ_{2p+1,k,ℓ}^{(1)} = ∂_z†Δᵖ(e^{−|z|²/2}P_{k,ℓ})`, …,
  equal to `e^{−|z|²/2} H_{s,k,ℓ} P_{k,ℓ}` (`toSmoothC_ghcWavelet`), to `4ᵖ∂_z†(∂_z∂_z†)ᵖ(e^{−|z|²/2}P)`, …
  (`ghcWavelet_eq_four_pow`), and to `(−1)ᵖ¼(∂_X^{2p+1} + i∂_{X|}^{2p+1})(e^{−|z|²/2}P)`, …
  (`ghcWavelet_eq_dirac`);
* `unitaryFourier_ghcWavelet` — **(14), (17)**: `F[ψ^{(1)}] = (−1)ᵖ(i/2)(−i)^{k+ℓ} w|w|^{2p}e^{−|w|²/2}P(w)`, …;
* `integral_ghcWavelet_moments`, `integral_ghcWavelet` — the vanishing moments `∫ P_q†ψ = 0`, `q < 2p + 1`,
  and the zero momentum;
* `genCliffordHermiteWavelet_ghcWavelet` — §8: the generalized Clifford–Hermite wavelets
  `ψ_{r,k+ℓ}(X) = (−1)^r ∂_X^r(e^{−|X|²/2}P)` and `ψ_{r,k+ℓ}(X|)` in terms of the four types.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem SchwartzMap Real
open scoped TensorProduct

namespace CliffordAnalysis

variable {m n : ℕ}

local notation "𝔚" => schwartzDiracWeyl (n + n)
local notation "𝔉" => schwartzDiracWeylFourier (n + n)
local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)

/-! ## `P = Q₁ + i Q₂` -/

/-- A real Clifford polynomial, read in `ℂ_m`, is a polynomial function. -/
private theorem exists_mem_clifPolyFun_realize (Q : CliffordPolynomial m) :
    ∃ d, (fun x : EuclideanSpace ℝ (Fin m) => cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x))) ∈
      clifPolyFun m d := by
  induction Q using TensorProduct.inductionOn with
  | tmul a q =>
    refine ⟨q.totalDegree, ?_⟩
    have h := mem_clifPolyFun_of (m := m) (isPolyDegLE_eval q) (cliffordC m a)
    convert h using 2 with x
    rw [show cliffordPolynomialRealize m (a ⊗ₜ q) (WithLp.ofLp x) =
      MvPolynomial.eval (WithLp.ofLp x) q • a from rfl, map_smul, Complex.coe_smul]
  | add Q R hQ hR =>
    obtain ⟨d, hd⟩ := hQ
    obtain ⟨e, he⟩ := hR
    refine ⟨max d e, ?_⟩
    have := add_mem_clifPolyFun' (clifPolyFun_mono (le_max_left d e) hd)
      (clifPolyFun_mono (le_max_right d e) he)
    convert this using 2 with x
    rw [map_add, Pi.add_apply, map_add]

theorem exists_mem_clifPolyFun_realizeC (Q₁ Q₂ : CliffordPolynomial m) :
    ∃ d, (fun x : EuclideanSpace ℝ (Fin m) => cliffordC m (cliffordPolynomialRealize m Q₁ (WithLp.ofLp x)) +
      Complex.I • cliffordC m (cliffordPolynomialRealize m Q₂ (WithLp.ofLp x))) ∈ clifPolyFun m d := by
  obtain ⟨d, hd⟩ := exists_mem_clifPolyFun_realize Q₁
  obtain ⟨e, he⟩ := exists_mem_clifPolyFun_realize Q₂
  exact ⟨max d e, add_mem_clifPolyFun' (clifPolyFun_mono (le_max_left d e) hd)
    (smul_mem_clifPolyFun' _ (clifPolyFun_mono (le_max_right d e) he))⟩

/-- **`P = Q₁ + i Q₂`**: the `ℂ_m`-valued polynomial with real part `Q₁` and imaginary part `Q₂`. -/
def realizeC (Q₁ Q₂ : CliffordPolynomial m) : cliffordSmoothFun m :=
  ⟨fun x => cliffordC m (cliffordPolynomialRealize m Q₁ (WithLp.ofLp x)) +
      Complex.I • cliffordC m (cliffordPolynomialRealize m Q₂ (WithLp.ofLp x)),
    mem_cliffordSmoothFun.2 (contDiff_of_mem_clifPolyFun (exists_mem_clifPolyFun_realizeC Q₁ Q₂).choose_spec)⟩

theorem realizeC_apply (Q₁ Q₂ : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    realizeC Q₁ Q₂ x = cliffordC m (cliffordPolynomialRealize m Q₁ (WithLp.ofLp x)) +
      Complex.I • cliffordC m (cliffordPolynomialRealize m Q₂ (WithLp.ofLp x)) := rfl

private theorem isPoly_realizeC (Q₁ Q₂ : CliffordPolynomial m) : IsPoly (realizeC Q₁ Q₂) :=
  ⟨_, (exists_mem_clifPolyFun_realizeC Q₁ Q₂).choose_spec⟩

variable (m) in
/-- **`e^{−|X|²/2} P`** in `𝓢(ℝᵐ; ℂ_m)`, `P = Q₁ + i Q₂`, through the order-`0` generalized
Clifford–Hermite wavelets of [BS01b]. -/
def gaussRealize (Q₁ Q₂ : CliffordPolynomial m) (d : ℕ) : CliffordSchwartz m :=
  genCliffordHermiteWaveletSchwartz m Q₁ d 0 + Complex.I • genCliffordHermiteWaveletSchwartz m Q₂ d 0

private theorem genCliffordHermiteWaveletSchwartz_zero_apply {d : ℕ} {Q : CliffordPolynomial m}
    (hQ : Q ∈ homogeneousCliffordSubmodule m d) (hQm : PolynomialMonogenic Q) (x : EuclideanSpace ℝ (Fin m)) :
    genCliffordHermiteWaveletSchwartz m Q d 0 x =
      ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) • cliffordC m (cliffordPolynomialRealize m Q (WithLp.ofLp x)) := by
  rw [genCliffordHermiteWaveletSchwartz_apply hQ hQm, genCliffordHermiteWavelet,
    (cliffordHermiteRadial_even_le_four d _).1, one_mul, map_smul, Complex.coe_smul,
    norm_sq_eq_euclideanNormSq_ofLp, neg_div]

section Realize

variable {d : ℕ} {Q₁ Q₂ : CliffordPolynomial m} (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule m d)
  (hQ₁m : PolynomialMonogenic Q₁) (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule m d) (hQ₂m : PolynomialMonogenic Q₂)
include hQ₁ hQ₁m hQ₂ hQ₂m

/-- `e^{−|X|²/2}(Q₁ + i Q₂)` is the Gaussian times `P = Q₁ + i Q₂`. -/
theorem toSmoothC_gaussRealize :
    toSmoothC (gaussRealize m Q₁ Q₂ d) = gaussianMulC m (realizeC Q₁ Q₂) :=
  cliffordSmoothFun.ext fun x => by
    rw [toSmoothC_apply, gaussRealize, add_apply, smul_apply,
      genCliffordHermiteWaveletSchwartz_zero_apply hQ₁ hQ₁m, genCliffordHermiteWaveletSchwartz_zero_apply hQ₂ hQ₂m,
      gaussianMulC_apply, realizeC_apply, smul_add, smul_comm Complex.I]

/-- **The Hecke identity** `F[e^{−|X|²/2} P] = (−i)^d e^{−|X|²/2} P` for `P = Q₁ + i Q₂` homogeneous of degree
`d` and monogenic, `m ≥ 1`. -/
theorem unitaryFourier_gaussRealize (hm : 0 < m) :
    unitaryFourier _ _ (gaussRealize m Q₁ Q₂ d) = ((-Complex.I) ^ d) • gaussRealize m Q₁ Q₂ d := by
  have key : ∀ {Q : CliffordPolynomial m}, Q ∈ homogeneousCliffordSubmodule m d → PolynomialMonogenic Q →
      unitaryFourier _ _ (genCliffordHermiteWaveletSchwartz m Q d 0) =
        ((-Complex.I) ^ d) • genCliffordHermiteWaveletSchwartz m Q d 0 := by
    intro Q hQ hQm
    refine SchwartzMap.ext fun u => ?_
    have h := cliffordHat_genCliffordHermiteWaveletSchwartz hQ hQm hm 0 u
    rw [cliffordHat_eq_unitaryFourier, zero_add, pow_zero, one_mul] at h
    have hc : ((2 * π) ^ ((m : ℝ) / 2) : ℝ) ≠ 0 := by positivity
    rw [smul_apply, genCliffordHermiteWaveletSchwartz_zero_apply hQ hQm, smul_smul]
    apply smul_right_injective _ hc
    simp only
    rw [h, ← Complex.coe_smul, smul_smul, norm_sq_eq_euclideanNormSq_ofLp, neg_div]
    congr 1
    ring
  rw [gaussRealize, map_add, map_smul, key hQ₁ hQ₁m, key hQ₂ hQ₂m, smul_comm Complex.I, smul_add]

end Realize

/-! ## The mother wavelets -/

/-- **`ψ_{2p+1,k,ℓ}^{(1)} = ∂_z†Δᵖ(e^{−|z|²/2}P_{k,ℓ})`**, `P_{k,ℓ} = Q₁ + i Q₂`. -/
def ghcWavelet₁ (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDiracDagger * (𝔚).laplacian ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))

/-- **`ψ_{2p+1,k,ℓ}^{(2)} = ∂_zΔᵖ(e^{−|z|²/2}P_{k,ℓ})`**. -/
def ghcWavelet₂ (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDirac * (𝔚).laplacian ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))

/-- **`ψ_{2p+2,k,ℓ}^{(3)} = ∂_z∂_z†Δᵖ(e^{−|z|²/2}P_{k,ℓ})`**. -/
def ghcWavelet₃ (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDirac * (𝔚).hDiracDagger * (𝔚).laplacian ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))

/-- **`ψ_{2p+2,k,ℓ}^{(4)} = ∂_z†∂_zΔᵖ(e^{−|z|²/2}P_{k,ℓ})`**. -/
def ghcWavelet₄ (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ) : CliffordSchwartz (n + n) :=
  ((𝔚).hDiracDagger * (𝔚).hDirac * (𝔚).laplacian ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))

variable {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}

/-- **`ψ^{(1)} = 4ᵖ∂_z†(∂_z∂_z†)ᵖ(e^{−|z|²/2}P)`**, **`ψ^{(2)} = 4ᵖ∂_z(∂_z†∂_z)ᵖ(e^{−|z|²/2}P)`**,
**`ψ^{(3)} = 4ᵖ(∂_z∂_z†)^{p+1}(e^{−|z|²/2}P)`**, **`ψ^{(4)} = 4ᵖ(∂_z†∂_z)^{p+1}(e^{−|z|²/2}P)`** (§§5, 7). -/
theorem ghcWavelet_eq_four_pow (p : ℕ) :
    ghcWavelet₁ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • ((𝔚).hDiracDagger * ((𝔚).hDirac * (𝔚).hDiracDagger) ^ p)
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      ghcWavelet₂ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • ((𝔚).hDirac * ((𝔚).hDiracDagger * (𝔚).hDirac) ^ p)
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      ghcWavelet₃ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • (((𝔚).hDirac * (𝔚).hDiracDagger) ^ (p + 1))
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      ghcWavelet₄ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • (((𝔚).hDiracDagger * (𝔚).hDirac) ^ (p + 1))
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) := by
  have hc : ∀ (a b : Module.End ℂ (CliffordSchwartz (n + n))) (j : ℕ), (a * b) ^ j * a = a * (b * a) ^ j := by
    intro a b j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, pow_succ, ← mul_assoc a, ← ih]; simp only [mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ghcWavelet₁, hDiracDagger_mul_laplacian_pow, hc]; rfl
  · rw [ghcWavelet₂, hDirac_mul_laplacian_pow, hc]; rfl
  · rw [ghcWavelet₃, hDirac_mul_hDiracDagger_mul_laplacian_pow, ← pow_succ]; rfl
  · rw [ghcWavelet₄, hDiracDagger_mul_hDirac_mul_laplacian_pow, ← pow_succ]; rfl

/-- **[BDeSDeSS09, §§5, 7]**: `ψ^{(1)} = (−1)ᵖ¼(∂_X^{2p+1} + i∂_{X|}^{2p+1})(e^{−|z|²/2}P)`,
`ψ^{(2)} = (−1)ᵖ¼(−∂_X^{2p+1} + i∂_{X|}^{2p+1})(e^{−|z|²/2}P)`,
`ψ^{(3)} = (−1)^{p+1}⅛(∂_X^{2p+2} + i∂_X^{2p+1}∂_{X|})(e^{−|z|²/2}P)` and
`ψ^{(4)} = (−1)^{p+1}⅛(∂_X^{2p+2} − i∂_X^{2p+1}∂_{X|})(e^{−|z|²/2}P)`. -/
theorem ghcWavelet_eq_dirac (p : ℕ) :
    ghcWavelet₁ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ p / 4) • (((𝔚).dirac ^ (2 * p + 1) +
      Complex.I • (𝔚).twistedDirac ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
    ghcWavelet₂ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ p / 4) • ((-(𝔚).dirac ^ (2 * p + 1) +
      Complex.I • (𝔚).twistedDirac ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
    ghcWavelet₃ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ (p + 1) / 8) • (((𝔚).dirac ^ (2 * p + 2) +
      Complex.I • ((𝔚).dirac ^ (2 * p + 1) * (𝔚).twistedDirac)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
    ghcWavelet₄ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ (p + 1) / 8) • (((𝔚).dirac ^ (2 * p + 2) -
      Complex.I • ((𝔚).dirac ^ (2 * p + 1) * (𝔚).twistedDirac)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) := by
  obtain ⟨a1, a2⟩ := hDiracDagger_mul_laplacian_pow_eq_dirac (𝔚) p
  obtain ⟨b1, b2⟩ := hDirac_mul_hDiracDagger_mul_laplacian_pow_eq_dirac (𝔚) p
  exact ⟨by rw [ghcWavelet₁, a1]; rfl, by rw [ghcWavelet₂, a2]; rfl, by rw [ghcWavelet₃, b1]; rfl,
    by rw [ghcWavelet₄, b2]; rfl⟩

section Monogenic

variable (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
  (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂)
include hQ₁ hQ₁m hQ₂ hQ₂m

/-- The mother wavelets are `e^{−|z|²/2}` times the Gaussian shifted operators applied to `P`. -/
private theorem toSmoothC_ghcWavelet_shift (p : ℕ) :
    toSmoothC (ghcWavelet₁ Q₁ Q₂ k ℓ p) = gaussianMulC _
        (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p) (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₂ Q₁ Q₂ k ℓ p) = gaussianMulC _
        (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p) (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₃ Q₁ Q₂ k ℓ p) = gaussianMulC _
        (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.laplacian ^ p)
          (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₄ Q₁ Q₂ k ℓ p) = gaussianMulC _
        (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac * (𝒮).gaussShift.laplacian ^ p)
          (realizeC Q₁ Q₂)) := by
  obtain ⟨-, -, hD, hDd⟩ := intertwinesC_toSmoothC_herm (n := n)
  have hL := intertwinesC_pow (intertwinesC_toSmoothC (m := n + n)).2.2.2.2.1 p
  obtain ⟨h1, h2, h3, h4⟩ := (𝒮).rodrigues_semiconj smoothDiracWeylC_D_mul_gaussianMulC
    smoothDiracWeylC_G_mul_gaussianMulC p
  have hG := toSmoothC_gaussRealize hQ₁ hQ₁m hQ₂ hQ₂m
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ghcWavelet₁, (hDd.mul hL).apply, hG, ← mul_apply_eq_comp, h1, mul_apply_eq_comp]
  · rw [ghcWavelet₂, (hD.mul hL).apply, hG, ← mul_apply_eq_comp, h2, mul_apply_eq_comp]
  · rw [ghcWavelet₃, ((hD.mul hDd).mul hL).apply, hG, ← mul_apply_eq_comp, h3, mul_apply_eq_comp]
  · rw [ghcWavelet₄, ((hDd.mul hD).mul hL).apply, hG, ← mul_apply_eq_comp, h4, mul_apply_eq_comp]

/-- **The mother wavelets are `e^{−|z|²/2} H_{s,k,ℓ} P_{k,ℓ}`** (§§5, 7, with (12)), for `P_{k,ℓ} = Q₁ + i Q₂`
an `h`-spherical monogenic of degree `(k, ℓ)`. -/
theorem toSmoothC_ghcWavelet (hP : (𝒮).IsHSphericalMonogenic (realizeC Q₁ Q₂) k ℓ) (p : ℕ) :
    toSmoothC (ghcWavelet₁ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcOdd₁ k ℓ p (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₂ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₃ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcEven₁ k ℓ p (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₄ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcEven₂ k ℓ p (realizeC Q₁ Q₂)) := by
  obtain ⟨h1, h2, h3, h4⟩ := toSmoothC_ghcWavelet_shift hQ₁ hQ₁m hQ₂ hQ₂m (k := k) (ℓ := ℓ) p
  obtain ⟨r1, r2, r3, r4⟩ := ghc_rodrigues hP p
  exact ⟨by rw [h1, r1], by rw [h2, r2], by rw [h3, r3], by rw [h4, r4]⟩

/-- **(14) and (17)** [BDeSDeSS09, §§5, 7], with the Fourier transforms of types two and four:
`F[ψ^{(1)}] = (−1)ᵖ(i/2)(−i)^{k+ℓ} w|w|^{2p}(e^{−|w|²/2}P)`, `F[ψ^{(2)}] = (−1)ᵖ(i/2)(−i)^{k+ℓ} w†|w|^{2p}(e^{−|w|²/2}P)`,
`F[ψ^{(3)}] = (−1)^{p+1}¼(−i)^{k+ℓ} w†w|w|^{2p}(e^{−|w|²/2}P)`, `F[ψ^{(4)}] = (−1)^{p+1}¼(−i)^{k+ℓ} w w†|w|^{2p}(e^{−|w|²/2}P)`,
in the frequency variable (`z`, `z†`, `|x|²` of the Schwartz system); `(−1)ᵖ(i/2)(−i)^{k+ℓ} = (−1)^{p+k+ℓ}i^{k+ℓ+1}/2`. -/
theorem unitaryFourier_ghcWavelet (hn : 0 < n) (p : ℕ) :
    unitaryFourier _ _ (ghcWavelet₁ Q₁ Q₂ k ℓ p) = ((-1 : ℂ) ^ p * (Complex.I / 2) * (-Complex.I) ^ (k + ℓ)) •
        (𝔚).hz (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
      unitaryFourier _ _ (ghcWavelet₂ Q₁ Q₂ k ℓ p) = ((-1 : ℂ) ^ p * (Complex.I / 2) * (-Complex.I) ^ (k + ℓ)) •
        (𝔚).hzDagger (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
      unitaryFourier _ _ (ghcWavelet₃ Q₁ Q₂ k ℓ p) =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (-Complex.I) ^ (k + ℓ)) •
          (𝔚).hzDagger ((𝔚).hz (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)))) ∧
      unitaryFourier _ _ (ghcWavelet₄ Q₁ Q₂ k ℓ p) =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (-Complex.I) ^ (k + ℓ)) •
          (𝔚).hz ((𝔚).hzDagger (((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)))) ∧
      (-1 : ℂ) ^ p * (Complex.I / 2) * (-Complex.I) ^ (k + ℓ) =
        (-1) ^ (p + k + ℓ) * Complex.I ^ (k + ℓ + 1) / 2 := by
  have hF := unitaryFourier_gaussRealize hQ₁ hQ₁m hQ₂ hQ₂m (by omega : 0 < n + n)
  have hL : unitaryFourier _ _ (((𝔚).laplacian ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) =
      ((-1 : ℂ) ^ p * (-Complex.I) ^ (k + ℓ)) • ((𝔚).normSq ^ p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) := by
    have h := LinearMap.congr_fun ((𝔉).F_laplacian_pow p) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))
    have hneg : (-(𝔚).normSq) ^ p = ((-1 : ℂ) ^ p) • (𝔚).normSq ^ p := by
      rw [← neg_one_smul ℂ (𝔚).normSq, _root_.smul_pow]
    rw [hneg, mul_apply_eq_comp, mul_apply_eq_comp, schwartzDiracWeylFourier_F_apply,
      schwartzDiracWeylFourier_F_apply, hF] at h
    rw [h, LinearMap.smul_apply, map_smul, smul_smul]
  have hd : ∀ f, unitaryFourier _ _ ((𝔚).hDirac f) = (Complex.I / 2) • (𝔚).hzDagger (unitaryFourier _ _ f) :=
    fun f => by simpa only [mul_apply_eq_comp, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply]
      using LinearMap.congr_fun (𝔉).F_hDirac f
  have hdd : ∀ f, unitaryFourier _ _ ((𝔚).hDiracDagger f) = (Complex.I / 2) • (𝔚).hz (unitaryFourier _ _ f) :=
    fun f => by simpa only [mul_apply_eq_comp, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply]
      using LinearMap.congr_fun (𝔉).F_hDiracDagger f
  have hI : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4) := by
    rw [div_mul_div_comm, Complex.I_mul_I]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ghcWavelet₁, mul_apply_eq_comp, hdd, hL, map_smul, smul_smul]; congr 1; ring
  · rw [ghcWavelet₂, mul_apply_eq_comp, hd, hL, map_smul, smul_smul]; congr 1; ring
  · rw [ghcWavelet₃, mul_apply_eq_comp, mul_apply_eq_comp, hd, hdd, hL, map_smul, map_smul, map_smul,
      smul_smul, smul_smul, pow_succ]
    congr 1
    linear_combination ((-1 : ℂ) ^ p * (-Complex.I) ^ (k + ℓ)) * hI
  · rw [ghcWavelet₄, mul_apply_eq_comp, mul_apply_eq_comp, hdd, hd, hL, map_smul, map_smul, map_smul,
      smul_smul, smul_smul, pow_succ]
    congr 1
    linear_combination ((-1 : ℂ) ^ p * (-Complex.I) ^ (k + ℓ)) * hI
  · rw [neg_pow, pow_add, pow_add, pow_succ]; ring

/-- **[BDeSDeSS09, §§5, 7]: the vanishing moments** `∫ P_q†ψ = 0` for every polynomial `P_q` of degree
`q < 2p + 1` (types one and two; the paper's "vanishing moments up to order `2p`" for types three and four,
which hold up to `q < 2p + 2`). -/
theorem integral_ghcWavelet_moments (p : ℕ) {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : PolyLE f d) :
    (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
      (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₂ Q₁ Q₂ k ℓ p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₃ Q₁ Q₂ k ℓ p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₄ Q₁ Q₂ k ℓ p x) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := toSmoothC_ghcWavelet_shift hQ₁ hQ₁m hQ₂ hQ₂m (k := k) (ℓ := ℓ) p
  have hP := isPoly_realizeC Q₁ Q₂
  have hv : ∀ (ψ : CliffordSchwartz (n + n)) (H : cliffordSmoothFun (n + n)), toSmoothC ψ = gaussianMulC _ H →
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ψ x) = gaussPair f H := by
    intro ψ H hψ
    rw [← integral_dagger_mul_eq_gaussPair]
    congr 1
    funext x
    rw [← toSmoothC_apply, hψ, gaussianMulC_apply]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hv _ _ h1, (gaussAdj_gaussShift_hDiracDagger.mul (gaussAdj_gaussShift_laplacian.pow p)).2.2 f _
      hf.isPoly hP, mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
      laplacian_pow_apply_eq_zero PolyLE.hDirac PolyLE.hDirac_eq_zero hf h, neg_zero, gaussPair_zero_left]
  · rw [hv _ _ h2, (gaussAdj_gaussShift_hDirac.mul (gaussAdj_gaussShift_laplacian.pow p)).2.2 f _
      hf.isPoly hP, mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
      laplacian_pow_apply_eq_zero PolyLE.hDiracDagger PolyLE.hDiracDagger_eq_zero hf h, neg_zero,
      gaussPair_zero_left]
  · rw [hv _ _ h3, ((gaussAdj_gaussShift_hDirac.mul gaussAdj_gaussShift_hDiracDagger).mul
      (gaussAdj_gaussShift_laplacian.pow p)).2.2 f _ hf.isPoly hP]
    convert gaussPair_zero_left (realizeC Q₁ Q₂)
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [PolyLE.hDiracDagger_eq_zero hf, map_zero, map_zero]
    · exact laplacian_pow_apply_eq_zero (d := d - 1) PolyLE.hDirac PolyLE.hDirac_eq_zero
        (PolyLE.hDiracDagger hf) (by omega)
  · rw [hv _ _ h4, ((gaussAdj_gaussShift_hDiracDagger.mul gaussAdj_gaussShift_hDirac).mul
      (gaussAdj_gaussShift_laplacian.pow p)).2.2 f _ hf.isPoly hP]
    convert gaussPair_zero_left (realizeC Q₁ Q₂)
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, map_neg, neg_neg]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [PolyLE.hDirac_eq_zero hf, map_zero, map_zero]
    · exact laplacian_pow_apply_eq_zero (d := d - 1) PolyLE.hDiracDagger PolyLE.hDiracDagger_eq_zero
        (PolyLE.hDirac hf) (by omega)

/-- **[BDeSDeSS09, §§5, 7]: zero momentum**, `∫ ψ = 0` for the four types. -/
theorem integral_ghcWavelet (p : ℕ) :
    ∫ x, ghcWavelet₁ Q₁ Q₂ k ℓ p x = 0 ∧ ∫ x, ghcWavelet₂ Q₁ Q₂ k ℓ p x = 0 ∧
      ∫ x, ghcWavelet₃ Q₁ Q₂ k ℓ p x = 0 ∧ ∫ x, ghcWavelet₄ Q₁ Q₂ k ℓ p x = 0 := by
  have h1 : ∀ v : V, cliffordCoordMul (cliffordDagger (n + n) (smoothOneC (n + n) 0)) v = v := fun v => by
    rw [smoothOneC_apply, cliffordDagger_cliffordC, cliffordConj_one, cliffordCoordMul_cliffordC_one_left]
  obtain ⟨m1, m2, m3, m4⟩ := integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p (PolyLE.one 0)
  simp only [smoothOneC_apply] at h1 m1 m2 m3 m4
  simp only [h1] at m1 m2 m3 m4
  exact ⟨m1 (by omega), m2 (by omega), m3 (by omega), m4 (by omega)⟩

end Monogenic

/-! ## §8: the generalized Clifford–Hermite wavelets -/

/-- **The generalized Clifford–Hermite wavelets of [BS01b] for `P = Q₁ + i Q₂`**:
`ψ_{r,d}(X) = (−1)^r ∂_X^r(e^{−|X|²/2}P) = e^{−|X|²/2}H_{r,d}(X)P`, the wavelets
`genCliffordHermiteWaveletSchwartz` of `Q₁` and `Q₂`. -/
theorem neg_dirac_pow_gaussRealize (d r : ℕ) :
    ((-(𝔚).dirac) ^ r) (gaussRealize (n + n) Q₁ Q₂ d) =
      genCliffordHermiteWaveletSchwartz (n + n) Q₁ d r +
        Complex.I • genCliffordHermiteWaveletSchwartz (n + n) Q₂ d r := by
  simp only [gaussRealize, genCliffordHermiteWaveletSchwartz]
  rw [show (-(𝔚).dirac) ^ r = ((-1 : ℂ) ^ r) • (𝔚).dirac ^ r by
    rw [← neg_one_smul ℂ (𝔚).dirac, _root_.smul_pow]]
  simp only [LinearMap.smul_apply, map_add, map_smul, pow_zero, one_mul, one_apply_eq_self]
  module

/-- **[BDeSDeSS09, §8]**: `ψ_{2p+1,k+ℓ}(X) = (−1)^{p−1}2(ψ^{(1)} − ψ^{(2)})`,
`ψ_{2p+1,k+ℓ}(X|) = (−1)^{p−1}(2/i)(ψ^{(1)} + ψ^{(2)})` and
`ψ_{2p+2,k+ℓ}(X) = ψ_{2p+2,k+ℓ}(X|) = (−1)^{p−1}4(ψ^{(3)} + ψ^{(4)})`, with
`ψ_{r,t}(X) = (−1)^r ∂_X^r(e^{−|X|²/2}P_t)`, `ψ_{r,t}(X|) = (−1)^r ∂_{X|}^r(e^{−|X|²/2}P_t)`. -/
theorem ghcWavelet_euclidean (p : ℕ) :
    ((-(𝔚).dirac) ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((2 : ℂ) * (-1) ^ (p + 1)) • (ghcWavelet₁ Q₁ Q₂ k ℓ p - ghcWavelet₂ Q₁ Q₂ k ℓ p) ∧
    ((-(𝔚).twistedDirac) ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((2 / Complex.I) * (-1) ^ (p + 1)) • (ghcWavelet₁ Q₁ Q₂ k ℓ p + ghcWavelet₂ Q₁ Q₂ k ℓ p) ∧
    ((-(𝔚).dirac) ^ (2 * p + 2)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((4 : ℂ) * (-1) ^ (p + 1)) • (ghcWavelet₃ Q₁ Q₂ k ℓ p + ghcWavelet₄ Q₁ Q₂ k ℓ p) ∧
    ((-(𝔚).twistedDirac) ^ (2 * p + 2)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((4 : ℂ) * (-1) ^ (p + 1)) • (ghcWavelet₃ Q₁ Q₂ k ℓ p + ghcWavelet₄ Q₁ Q₂ k ℓ p) := by
  have ho : ∀ T : Module.End ℂ (CliffordSchwartz (n + n)), (-T) ^ (2 * p + 1) = -T ^ (2 * p + 1) :=
    fun T => Odd.neg_pow ⟨p, rfl⟩ T
  have he : ∀ T : Module.End ℂ (CliffordSchwartz (n + n)), (-T) ^ (2 * p + 2) = T ^ (2 * p + 2) :=
    fun T => Even.neg_pow ⟨p + 1, by ring⟩ T
  have h2 : (-1 : ℂ) ^ (2 * p) = 1 := Even.neg_one_pow ⟨p, by ring⟩
  have hsum : ghcWavelet₃ Q₁ Q₂ k ℓ p + ghcWavelet₄ Q₁ Q₂ k ℓ p =
      ((1 / 4 : ℂ) • (𝔚).laplacian ^ (p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) := by
    rw [ghcWavelet₃, ghcWavelet₄, ← LinearMap.add_apply, hDirac_mul_hDiracDagger_add_mul_laplacian_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ho, dirac_pow_two_mul_add_one_eq, LinearMap.neg_apply, LinearMap.smul_apply, sub_mul,
      LinearMap.sub_apply, ← ghcWavelet₁, ← ghcWavelet₂, ← neg_smul]
    congr 1; rw [pow_succ]; ring
  · rw [ho, twistedDirac_pow_two_mul_add_one_eq, LinearMap.neg_apply, LinearMap.smul_apply, add_mul,
      LinearMap.add_apply, ← ghcWavelet₁, ← ghcWavelet₂, ← neg_smul]
    congr 1; rw [pow_succ, div_eq_mul_inv, Complex.inv_I]; ring
  · rw [he, (dirac_pow_two_mul_add_two_eq (𝔚) p).1, hsum, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_smul]
    congr 1; rw [pow_succ]; ring
  · rw [he, (dirac_pow_two_mul_add_two_eq (𝔚) p).2, hsum, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_smul]
    congr 1; rw [pow_succ]; ring

end CliffordAnalysis
