/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.GeneralizedHermitianCliffordHermiteCWT
public import CliffordAnalysis.Hermitian.HermitianCliffordHermiteCWT
public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteAnnihilation

/-!
# [BDeSDeSS09]: Generalized Hermitean Clifford–Hermite polynomials and the associated wavelet transform

F. Brackx, H. De Schepper, N. De Schepper and F. Sommen, "Generalized Hermitean Clifford–Hermite
polynomials and the associated wavelet transform," *Math. Methods Appl. Sci.* **32** (2009), no. 5,
606–630, DOI 10.1002/mma.1057. Read in full on the authors' preprint (26 pp., the published text; the
docstrings give its pages).

The setting. §2 recalls the generalized Clifford–Hermite polynomials `H_{s,k}` of [Sommen 1988] on
`ℝᵐ` for a real inner spherical monogenic `P_k` (`cliffordHermite s P`, `cliffordHermiteRadial m k s`,
the library's [BS01b]). From §3 on, `ℝ^{2n}` with the Witt basis, `z`, `z†`, `∂_z`, `∂_z†`, `β`, `E_z`,
`E_{z†}` of a Dirac–Weyl system (`ClassicalAnalysis/DiracWeyl/HermitianDiracWeyl.lean`), here of
`smoothDiracWeylC (n + n)` on the smooth `ℂ_{2n}`-valued functions and `schwartzDiracWeyl (n + n)` on
`𝓢(ℝ^{2n}; ℂ_{2n})`; a Hermitean inner spherical monogenic `P_{k,ℓ}` is an `h`-spherical monogenic of
degree `(k, ℓ)` (`IsHSphericalMonogenic`). The four types `H_{s,k,ℓ}` are the multiplication operators
`ghcOdd₁ k ℓ p`, `ghcOdd₂`, `ghcEven₁`, `ghcEven₂` (`ClassicalAnalysis/DiracWeyl/HermitianGeneralizedCliffordHermite.lean`),
the polynomials themselves their values on the constant `1` (`ghcPoly₁ n k ℓ p`, …), `H_{s,k,ℓ}P` their
values on `P` (the pointwise product, `ghc_apply`); the Euclidean `H_{2p,k+ℓ}(X)`, `H_{2p+1,k+ℓ}(X)`,
`H_{2p+1,k+ℓ}(X|)` are `gchpEven`, `gchpOdd`, `gchpOddTw` (index `N = n + k + ℓ`). The Gaussian shift
`∂ⱼ ↦ ∂ⱼ − xⱼ` (`gaussShift`) carries `D(e^{−|z|²/2}·)` to `e^{−|z|²/2}D'(·)`, `∂'_z = −½z† + ∂_z`,
`∂'_z† = −½z + ∂_z†`, which are the paper's creation operators.

Where the formal statement departs from the paper:

* the polynomials `H_{s,k,ℓ}`, which (12) defines only through `H_{s,k,ℓ}P_{k,ℓ}`, are defined by their
  forms of Propositions 2 and 6 (`(−1)ᵖ(−½)zH̃_{2p,k+ℓ}`, …, Remark 2), and (12) is proved for every
  `P_{k,ℓ}` (`equation_12`); "a product of `s` factors `∂_z`, `∂_z†`" is read as the four operators the
  paper lists;
* the propositions on the polynomials themselves (1, 2, 3, 5, 6, 7 and Remark 2) are stated on the
  constant `1`; those on `H P` (4, 8, 9, Remark 1) on an `h`-spherical monogenic `P`, the operators acting
  on the product as in the paper; Propositions 4 and 8 are stated at `p + 1` (`H_{2p+3}`, `H_{2p+4}`), the
  paper's `H_{2p,k,ℓ}^{(3)}` of Propositions 8–9 being `H_{2(p−1)+2}` (`ghcEven₁ k ℓ (p − 1)`); the closed forms
  of Propositions 4 and 8 start from `H_1P = −½zP`, `H_2^{(3)}P = (−½z† + ∂_z)[−½zP]`;
* in §2 the dimension `m` is arbitrary and `P_k` a real Clifford polynomial; (1) is
  `exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize`; (5) is stated in Laguerre form
  (`ClassicalAnalysis.gchp_equation_5_laguerre`); "`H_{2p,k} = H̃_{2p,k} − 2pH̃_{2p−2,k}`" at `p + 1`; the
  orthogonality relation is stated for `(s, k) ≠ (s′, k′)`, the diagonal value depending on `P_k`, `P_{k′}`;
  in dimension `2n` the Rodrigues formula and (7) on `P_{k,ℓ}` are `section_4_euclidean`;
* §§5–8: `P_{k,ℓ} = Q₁ + iQ₂` with `Q₁`, `Q₂` real Clifford polynomials, homogeneous of degree `k + ℓ` and
  monogenic (`realizeC`); the mother wavelets are Schwartz functions (`ghcWavelet₁`, …, built on
  `e^{−|X|²/2}P = gaussRealize`), the Fourier transform the unitary one (`unitaryFourier`), and (14), (17)
  are stated in the operator form `F[ψ] = c z|x|^{2p}(e^{−|x|²/2}P)` of the Schwartz system in the frequency
  variable; the vanishing moments are the integrals `∫ P_q†ψ` for the polynomials `P_q` of degree `q`
  (`PolyLE`);
* §8: `ψ_{r,k+ℓ}(X) = (−1)^r∂_X^r(e^{−|X|²/2}P_{k+ℓ})` and `ψ_{r,k+ℓ}(X|) = (−1)^r∂_{X|}^r(e^{−|X|²/2}P_{k+ℓ})`
  for `P_{k+ℓ} = P_{k,ℓ}`, the former equal to [BS01b]'s wavelets of `Q₁` and `Q₂` (`section_8_wavelets`); the
  transform `T_{r,t}` is read with the kernels `a^{−n} s ψ(s̄(X − T)s/a) s̄` of p. 24 (`cliffordSpinWaveletTransform`),
  its refinement (`section_8_refinement`) is stated for Schwartz signals, and `C_{r,t}` is `cliffordSpinAdmissibility`
  of `ψ_{r,t}` for `r + t ≥ 1` (`section_8_admissibility`);
* §4, the adjointness: "two mutually adjoint types of odd order … two self-adjoint types of even order" is stated for
  the polynomials, `(H^{(1)})† = H^{(2)}`, …, at every point (`section_4_adjoint`);
* Remark 3: "cannot be expressed in terms of GCHP" is read as "is no combination of the generalized Clifford–Hermite
  polynomials", proved through the value at the origin, where every GCHP is a scalar and the difference is not,
  `n ≥ 1`; "purely imaginary" is `λ̄ = −λ` for the conjugation of the coefficients (`IsPurelyImaginary`, the paper's
  `λ = a + ib` with `a = 0`);
* §§5–7, the kernels and the transforms: the kernels `ψ^{a,B,s}` and the transforms `T_{(i)}` are those of
  [BS01, §4] (`cliffordSpinWaveletFamily`, `cliffordSpinWaveletTransform`), with `B ∈ ℂΛₙ` the vector `b ∈ ℝ^{2n}`
  (`2Re(W, B) = ⟨U, b⟩`) and the Fourier rules (15), (16) in the source's Fourier transform `cliffordHat` (the paper's
  factors `(2π)^{−n}` cancel); `ds` is the Haar measure `unitarySpinHaar n` of `Ũ(n)`: the Haar measure of
  `U(n) = SO_J(2n)`, normalized to `σ(S^{2n−1})` (the paper's substitution `sξs̄ = η` "turns the integration over
  `Ũ(n)` into an integration over the unit sphere"), lifted to `Spin(2n)` by a section and carried by `Ũ(n)`
  (`section_6_haar`); `dB ∧ dB† = (−2i)ⁿ dV(B)` is read as `dV(B)`, so that the paper's `C_{(i)}` is `(−2i)ⁿ C_ψ`,
  `C_ψ = ∫ |𝓕ψ(u)|²/|u|^{2n} du` (`cliffordSpinAdmissibility`); the signals are scalar Schwartz functions
  (`IsScalarSignal`); the reconstruction formula is stated weakly, paired with a second scalar signal;
* the admissibility constants are stated with `∫_{S^{2n−1}} |ξP(ξ)|² dσ` (type one), `∫ |ξ†P(ξ)|² dσ` (type two),
  `∫ |ξ†ξP(ξ)|² dσ` and `∫ |ξξ†P(ξ)|² dσ` (types three and four), each type with its own constant
  (`section_6_admissibility`); the printed `∫ |P(Ξ)|² dS` of `C_{(1)}`, `C_{(3)}`, from evaluating
  `|F[ψ^{(1)}](W)|² = ¼|W|^{4p}e^{−|W|²}|WP(W)|²` as `¼|W|^{4p+2}e^{−|W|²}|P(W)|²`, is refuted (*Errata*);
* p. 19, "for any `s ∈ Ũ(n)`: `H(s)[ψ^{(1)}] ≠ ψ^{(1)}`" is read as "not for every `s`" (taken literally it fails at `s = 1`):
  "some `s ∈ Ũ(n)` moves `ψ_{2p+1,k,ℓ}^{(1)}` for some `P_{k,ℓ}`" (`section_5_noninvariance`).

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration; the reader guide's errata list them
with the corrected forms.

This file is [BDeSDeSS09]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem MeasureTheory Polynomial FourierTransform

open scoped TensorProduct

namespace CliffordAnalysis.BDeSDeSS09

/-! §2: the generalized Clifford–Hermite polynomials (recall) -/

section Recall

variable {m k : ℕ} {P : CliffordPolynomial m}

/-- **(1)** [BDeSDeSS09, §2], p. 4: `(−∂_X)ˢ(e^{−|X|²/2}P_k) = H_{s,k}(X) e^{−|X|²/2}P_k`. -/
theorem equation_1 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ)
    (x : EuclideanPoint m) :
    Real.exp (euclideanNormSq x / 2) • ((fun h => -smoothDirac h)^[s]
      (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize m P y)) x =
        cliffordHermiteRadial m k s x * cliffordPolynomialRealize m P x :=
  exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm s x

/-- **(2)** [BDeSDeSS09, §2], p. 4: `∂_X[X^ℓP_k] = −C_{ℓ,k}X^{ℓ−1}P_k`, `C_{2j+1,k} = 2j + m + 2k`,
`C_{2j+2,k} = 2j + 2`. -/
theorem equation_2 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (j : ℕ) :
    polynomialDirac (polynomialPositionPower (2 * j + 1) P) =
        -(((2 * k + m + 2 * j : ℕ) : ℝ) • polynomialPositionPower (2 * j) P) ∧
      polynomialDirac (polynomialPositionPower (2 * j + 2) P) =
        -(((2 * j + 2 : ℕ) : ℝ) • polynomialPositionPower (2 * j + 1) P) :=
  ⟨polynomialDirac_polynomialPositionPower_odd hP hPm j, polynomialDirac_polynomialPositionPower_even hP hPm j⟩

/-- **[BDeSDeSS09, §2], p. 4**: `H_{2p,k}` contains only even powers of `X`, `H_{2p+1,k}` only odd ones. -/
theorem section_2_parity (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧
      cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P :=
  cliffordHermite_eq_hermiteSum hP hPm p

/-- **(3), (4)** [BDeSDeSS09, §2], p. 4: `H_{s+1,k}P_k = (X − ∂_X)[H_{s,k}P_k]`, and `H_{2p+1,k} = (X − ∂_X)[H_{2p,k}]`. -/
theorem equation_3_4 (s p : ℕ) :
    cliffordHermite (s + 1) P = polynomialPosition (cliffordHermite s P) - polynomialDirac (cliffordHermite s P) ∧
      (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * p) y -
        smoothDirac (cliffordHermiteRadial m k (2 * p)) y) = cliffordHermiteRadial m k (2 * p + 1) :=
  ⟨cliffordHermite_succ s P, ι_mul_cliffordHermiteRadial_sub_smoothDirac k p⟩

/-- **[BDeSDeSS09, §2], p. 4**: `H_{2p+2,k} = (X − ∂_X)[H_{2p+1,k}] − 2k(X/|X|²)H_{2p+1,k}`, `X ≠ 0`. -/
theorem section_2_even {y : EuclideanPoint m} (hy : y ≠ 0) (p : ℕ) :
    cliffordHermiteRadial m k (2 * p + 2) y =
      CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * p + 1) y -
        smoothDirac (cliffordHermiteRadial m k (2 * p + 1)) y -
          (2 * (k : ℝ)) • (((euclideanNormSq y)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
            cliffordHermiteRadial m k (2 * p + 1) y) :=
  cliffordHermiteRadial_two_mul_add_two_eq_sub hy k p

/-- **(5)** [BDeSDeSS09, §2], p. 4, in Laguerre form: `H_{2p+2,k} = (−|X|² + m + 2k)H̃_{2p,k} − ∂_X[H̃_{2p,k}]X`,
`α = m/2 + k`, `u = ½|X|²`. -/
theorem equation_5 (p : ℕ) (u : ℝ) :
    2 ^ (p + 1) * ((p + 1).factorial : ℝ) * (generalizedLaguerre ((m : ℝ) / 2 + k - 1) (p + 1)).eval u =
      (-2 * u + 2 * ((m : ℝ) / 2 + k)) * (2 ^ p * p.factorial * (generalizedLaguerre ((m : ℝ) / 2 + k) p).eval u) +
        2 * u * (2 ^ p * p.factorial * (derivative (generalizedLaguerre ((m : ℝ) / 2 + k) p)).eval u) :=
  gchp_equation_5_laguerre _ p u

/-- **(6)** [BDeSDeSS09, §2], p. 5: `∂_X[H_{s+1,k}P_k] = −C_{s+1,k}H_{s,k}P_k`, and the eigenvalue equation
`(X∂_X − ∂_X X)[H_{s,k}P_k] = α_{s,k}H_{s,k}P_k`, `α_{2p,k} = m + 2k`, `α_{2p+1,k} = −m − 2k + 2`. -/
theorem equation_6 (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 1) P) = -(positionPowerDiracConstant m k (s + 1) • cliffordHermite s P) ∧
      polynomialPosition (polynomialDirac (cliffordHermite s P)) - polynomialDirac (polynomialPosition
        (cliffordHermite s P)) = (positionPowerDiracConstant m k (s + 1) - positionPowerDiracConstant m k s) •
          cliffordHermite s P ∧
      positionPowerDiracConstant m k (s + 1) - positionPowerDiracConstant m k s =
        if Even s then (m : ℝ) + 2 * k else 2 - m - 2 * k :=
  ⟨polynomialDirac_cliffordHermite_succ hP hPm s, polynomialPosition_polynomialDirac_sub_cliffordHermite hP hPm s,
    positionPowerDiracConstant_succ_sub k s⟩

/-- **[BDeSDeSS09, §2], p. 5**: the differential equation `∂_X²[H_{s,k}P_k] − X∂_X[H_{s,k}P_k] − C_{s,k}H_{s,k}P_k = 0`. -/
theorem section_2_ode (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite s P)) - polynomialPosition (polynomialDirac (cliffordHermite s P)) -
      positionPowerDiracConstant m k s • cliffordHermite s P = 0 :=
  sub_eq_zero.2 (polynomialDirac_sub_polynomialPosition_cliffordHermite hP hPm s)

/-- **(7)** [BDeSDeSS09, §2], p. 5: `H_{2p,k}(X) = 2ᵖp! L_p^{m/2+k−1}(½|X|²)` and
`H_{2p+1,k}(X) = 2ᵖp! L_p^{m/2+k}(½|X|²) X = X H̃_{2p,k}(r)`. -/
theorem equation_7 (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre (k + m / 2 - 1) p).eval (euclideanNormSq x / 2)) •
        cliffordPolynomialRealize m P x ∧
    cliffordPolynomialRealize m (cliffordHermite (2 * p + 1) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre (k + m / 2) p).eval (euclideanNormSq x / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) :=
  ⟨cliffordPolynomialRealize_cliffordHermite_two_mul hP p x,
    cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hP p x⟩

/-- **[BDeSDeSS09, §2], p. 5**: `H_{2p+2,k} = H̃_{2p+2,k} − (2p + 2)H̃_{2p,k}`, in Laguerre form. -/
theorem section_2_tilde (p : ℕ) (u : ℝ) :
    2 ^ (p + 1) * (p + 1).factorial * (generalizedLaguerre ((m : ℝ) / 2 + k - 1) (p + 1)).eval u =
      2 ^ (p + 1) * (p + 1).factorial * (generalizedLaguerre ((m : ℝ) / 2 + k) (p + 1)).eval u -
        (2 * p + 2) * (2 ^ p * p.factorial * (generalizedLaguerre ((m : ℝ) / 2 + k) p).eval u) :=
  two_pow_mul_factorial_generalizedLaguerre_sub_one _ p u

/-- **[BDeSDeSS09, §2], p. 5**: the orthogonality `∫ (H_{s,k}P_k)†H_{s′,k′}P_{k′}e^{−|X|²/2} dV = 0` for
`(s, k) ≠ (s′, k′)`. -/
theorem section_2_orthogonality {k' : ℕ} {Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q)
    {s s' : ℕ} (h : s ≠ s' ∨ k ≠ k') :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (cliffordHermiteRadial m k s x * cliffordPolynomialRealize m P x) *
        (cliffordHermiteRadial m k' s' x * cliffordPolynomialRealize m Q x))) = 0 :=
  cliffordIntegral_exp_cliffordConj_cliffordHermiteRadial_mul_eq_zero hP hPm hQ hQm h

end Recall

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔚" => schwartzDiracWeyl (n + n)

/-! §3: the Hermitean Clifford setting (recall) -/

section Abstract

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R (n + n))

/-- **(8)** [BDeSDeSS09, §3], p. 6: the Grassmann (isotropy) and duality identities of the Witt basis. -/
theorem equation_8 (j k : Fin n) :
    S.witt j * S.witt k + S.witt k * S.witt j = 0 ∧
      S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 ∧
      S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 :=
  ⟨S.witt_anticomm j k, S.wittDagger_anticomm j k, S.witt_mul_wittDagger_add j k⟩

/-- **[BDeSDeSS09, §3], p. 7**: `X = z − z†`, `X| = −i(z + z†)` (so `z = ½(X + iX|)`, `z† = −½(X − iX|)`),
`∂_X = 2(∂_z† − ∂_z)`, `∂_{X|} = (2/i)(∂_z† + ∂_z)`, the isotropy `z² = (z†)² = ∂_z² = (∂_z†)² = 0`,
`Δ = 4(∂_z∂_z† + ∂_z†∂_z)` and `z z† + z†z = |z|²`. -/
theorem section_3_vectors :
    S.pos = S.hz - S.hzDagger ∧ S.twistedPos = (-Complex.I) • (S.hz + S.hzDagger) ∧
      S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) ∧
      (S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
        S.hDiracDagger * S.hDiracDagger = 0) ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
      S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq :=
  ⟨S.pos_eq, S.twistedPos_eq, S.dirac_eq, S.twistedDirac_eq, ⟨S.hz_mul_hz, S.hzDagger_mul_hzDagger,
    S.hDirac_mul_hDirac, S.hDiracDagger_mul_hDiracDagger⟩, S.laplacian_eq, S.hz_mul_hzDagger_add⟩

/-- **(9)** [BDeSDeSS09, §3], p. 8: `{z, ∂_z} = β + E_z`, `{z†, ∂_z†} = n − β + E_{z†}`, `{z, ∂_z†} = 0`,
`{z†, ∂_z} = 0`. -/
theorem equation_9 :
    S.hz * S.hDirac + S.hDirac * S.hz = S.spinEuler + S.hEuler ∧
      S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger = ((n : R) - S.spinEuler) + S.hEulerDagger ∧
      S.hz * S.hDiracDagger + S.hDiracDagger * S.hz = 0 ∧ S.hzDagger * S.hDirac + S.hDirac * S.hzDagger = 0 :=
  ⟨S.hz_mul_hDirac_add, S.hzDagger_mul_hDiracDagger_add, S.hz_mul_hDiracDagger_add, S.hzDagger_mul_hDirac_add⟩

/-- **(11)** [BDeSDeSS09, §3], p. 8: `F[∂_z f] = (i/2)w†F[f]`, `F[∂_z† f] = (i/2)w F[f]`, for an element `F` with
the commutation rules of the Fourier transform. -/
theorem equation_11 (T : DiracWeylFourier S) :
    T.F * S.hDirac = (Complex.I / 2) • (S.hzDagger * T.F) ∧
      T.F * S.hDiracDagger = (Complex.I / 2) • (S.hz * T.F) :=
  ⟨T.F_hDirac, T.F_hDiracDagger⟩

end Abstract

/-- **[BDeSDeSS09, §3], p. 7**: a Hermitean inner spherical monogenic of degree `(k, ℓ)` is a Euclidean inner
spherical monogenic of degree `k + ℓ`: `∂_X P = 0 = ∂_{X|} P`, `E P = (k + ℓ)P`. -/
theorem section_3_spherical_monogenic {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) :
    (𝒮).dirac P = 0 ∧ (𝒮).twistedDirac P = 0 ∧ (𝒮).euler P = ((k + ℓ : ℕ) : ℂ) • P :=
  hP.dirac_euler

/-- **(10)** [BDeSDeSS09, §3], p. 8: `Ũ(n) = {s ∈ Spin(2n) | ∃θ ≥ 0 : s̄I = e^{−iθ}I}`, and the Hermitean Dirac
operators are `Ũ(n)`-invariant, `[∂_z, L(s)] = 0 = [∂_z†, L(s)]`. -/
theorem equation_10 {s : EuclideanCliffordAlgebra (n + n)} :
    (s ∈ unitarySpin n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ ∃ θ : ℝ, 0 ≤ θ ∧
      oneTmul (star s) * (complexEucGens (n + n)).hermIdem =
        Complex.exp (-(θ * Complex.I)) • (complexEucGens (n + n)).hermIdem) ∧
    ∀ hs : s ∈ unitarySpin n, (𝒮).hDirac * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDirac ∧
      (𝒮).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDiracDagger :=
  ⟨Iff.rfl, fun hs => ⟨hDirac_comm_smoothSpinL hs, hDiracDagger_comm_smoothSpinL hs⟩⟩

/-- **[BDeSDeSS09, §3], p. 8**: the Fourier transform in the Hermitean variables, `⟨U, X⟩ = 2 Re(w, z)` and
`iⁿ/(4π)ⁿ (−2i)ⁿ = (2π)^{−n}`, `dz ∧ dz† = (−2i)ⁿ dV(X)`; it is an isometry of `L²(ℝ^{2n})`. -/
theorem section_3_fourier (u x : EuclideanSpace ℝ (Fin (n + n)))
    (f g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    2 * ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (zAt u j) * zAt x j).re = inner ℝ u x ∧
      Complex.I ^ n / (4 * (Real.pi : ℂ)) ^ n * (-2 * Complex.I) ^ n = 1 / (2 * (Real.pi : ℂ)) ^ n ∧
      ∫ y, cliffordPairingC (n + n) ((unitaryFourierL2 _ _ f : EuclideanSpace ℝ (Fin (n + n)) →
          CliffordCoordVec (n + n)) y) ((unitaryFourierL2 _ _ g : EuclideanSpace ℝ (Fin (n + n)) →
          CliffordCoordVec (n + n)) y) =
        ∫ y, cliffordPairingC (n + n) ((f : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) y)
          ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) y) :=
  ⟨re_sum_conj_zAt_mul_zAt u x, fourier_hermitean_constant, integral_cliffordPairingC_unitaryFourierL2 f g⟩

/-! §4: the generalized Hermitean Clifford–Hermite polynomials -/

/-- **[BDeSDeSS09, §4], p. 9**: `∂_z² = 0 = (∂_z†)²` and `Δ = 4(∂_z∂_z† + ∂_z†∂_z)`, so that the products of
`∂_z`, `∂_z†` are `∂_z†Δᵖ`, `∂_zΔᵖ`, `(∂_z∂_z†)Δᵖ`, `(∂_z†∂_z)Δᵖ`. -/
theorem section_4_operators :
    (𝒮).hDirac * (𝒮).hDirac = 0 ∧ (𝒮).hDiracDagger * (𝒮).hDiracDagger = 0 ∧
      (𝒮).laplacian = (4 : ℂ) • ((𝒮).hDirac * (𝒮).hDiracDagger + (𝒮).hDiracDagger * (𝒮).hDirac) :=
  ⟨(𝒮).hDirac_mul_hDirac, (𝒮).hDiracDagger_mul_hDiracDagger, (𝒮).laplacian_eq⟩

/-- **(12)** [BDeSDeSS09, §4], p. 9: the Rodrigues formula `D_s(∂_z, ∂_z†)(e^{−|z|²/2}P_{k,ℓ}) =
H_{s,k,ℓ}e^{−|z|²/2}P_{k,ℓ}` for the four types, `H_{s,k,ℓ}P` the pointwise product. -/
theorem equation_12 {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    (((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ P) = gaussianMulC _ ((𝒮).ghcOdd₁ k ℓ p P) ∧
      ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ P) = gaussianMulC _ ((𝒮).ghcOdd₂ k ℓ p P) ∧
      ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ P) =
        gaussianMulC _ ((𝒮).ghcEven₁ k ℓ p P) ∧
      ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ P) =
        gaussianMulC _ ((𝒮).ghcEven₂ k ℓ p P)) ∧
    ((𝒮).ghcOdd₁ k ℓ p P ξ = cliffordCoordMul (ghcPoly₁ n k ℓ p ξ) (P ξ) ∧
      (𝒮).ghcOdd₂ k ℓ p P ξ = cliffordCoordMul (ghcPoly₂ n k ℓ p ξ) (P ξ) ∧
      (𝒮).ghcEven₁ k ℓ p P ξ = cliffordCoordMul (ghcPoly₃ n k ℓ p ξ) (P ξ) ∧
      (𝒮).ghcEven₂ k ℓ p P ξ = cliffordCoordMul (ghcPoly₄ n k ℓ p ξ) (P ξ)) :=
  ⟨ghc_rodrigues_gaussian hP p, ghc_apply k ℓ p P ξ⟩

/-- **[BDeSDeSS09, §4], p. 9**: for `k = ℓ = 0` the Hermitean Clifford–Hermite polynomials of [BDeSDeSS07]. -/
theorem section_4_reduction (p : ℕ) :
    ghcPoly₁ n 0 0 p = hCliffordHermiteOdd₁ n p ∧ ghcPoly₂ n 0 0 p = hCliffordHermiteOdd₂ n p ∧
      ghcPoly₃ n 0 0 p = hCliffordHermiteEven₁ n p ∧ ghcPoly₄ n 0 0 p = hCliffordHermiteEven₂ n p := by
  obtain ⟨h1, h2, h3, h4⟩ := ghc_rodrigues (isHSphericalMonogenic_of_D_eq_zero (S := 𝒮) D_smoothOneC) p
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

/-- **[BDeSDeSS09, §4.1.1], p. 10, proof of Proposition 1**, with **(1), (7)** in dimension `2n` on `P_{k,ℓ}`:
`Δᵖ(e^{−|z|²/2}P) = (−1)ᵖH_{2p,k+ℓ}(X)e^{−|z|²/2}P`, i.e. `Δ'ᵖP = (−1)ᵖH_{2p,k+ℓ}(X)P`;
`(X − ∂_X)^{2p}P = H_{2p,k+ℓ}(X)P`, `(X − ∂_X)^{2p+1}P = H_{2p+1,k+ℓ}(X)P`, `(X| − ∂_{X|})^{2p+1}P = H_{2p+1,k+ℓ}(X|)P`. -/
theorem section_4_euclidean {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ)
    (p : ℕ) :
    ((𝒮).gaussShift.laplacian ^ p) P = ((-1 : ℂ) ^ p) • (𝒮).gchpEven (n + k + ℓ) p P ∧
      ((𝒮).gaussShift.dirac ^ (2 * p)) P = (𝒮).gchpEven (n + k + ℓ) p P ∧
      ((-(𝒮).gaussShift.dirac) ^ (2 * p + 1)) P = (𝒮).gchpOdd (n + k + ℓ) p P ∧
      ((-(𝒮).gaussShift.twistedDirac) ^ (2 * p + 1)) P = (𝒮).gchpOddTw (n + k + ℓ) p P :=
  ⟨gaussShift_laplacian_pow_hsm hP p, gaussShift_dirac_pow_hsm hP p, (gaussShift_dirac_pow_odd_hsm hP p).1,
    (gaussShift_dirac_pow_odd_hsm hP p).2⟩

/-- **Proposition 1** [BDeSDeSS09, §4.1.1], p. 9: `H_{2p+1,k,ℓ}^{(1)} = (−1)ᵖ(−½z + ∂_z†)[H_{2p,k+ℓ}(X)] =
(−1)ᵖ(−½z)H̃_{2p,k+ℓ}(X)`, `H_{2p+1,k,ℓ}^{(2)} = (−1)ᵖ(−½z† + ∂_z)[H_{2p,k+ℓ}(X)] = (−1)ᵖ(−½z†)H̃_{2p,k+ℓ}(X)`. -/
theorem proposition_1 (k ℓ p : ℕ) :
    ghcPoly₁ n k ℓ p = ((-1 : ℂ) ^ p) •
        (𝒮).gaussShift.hDiracDagger ((𝒮).gchpEven (n + k + ℓ) p (smoothOneC (n + n))) ∧
    ghcPoly₁ n k ℓ p = ((-1 : ℂ) ^ p) • ((-1 / 2 : ℂ) • (𝒮).hz ((𝒮).radOp (hTildePoly (n + k + ℓ) p)
        (smoothOneC (n + n)))) ∧
    ghcPoly₂ n k ℓ p = ((-1 : ℂ) ^ p) •
        (𝒮).gaussShift.hDirac ((𝒮).gchpEven (n + k + ℓ) p (smoothOneC (n + n))) ∧
    ghcPoly₂ n k ℓ p = ((-1 : ℂ) ^ p) • ((-1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).radOp (hTildePoly (n + k + ℓ) p)
        (smoothOneC (n + n)))) :=
  ghc_proposition_1 D_smoothOneC k ℓ p

/-- **Proposition 2** [BDeSDeSS09, §4.1.2], p. 10: `H_{2p+1,k,ℓ}^{(1)} = (−1)^{p−1}2^{p−1}p! z L_p^{n+k+ℓ}(½|z|²)`,
`H_{2p+1,k,ℓ}^{(2)} = (−1)^{p−1}2^{p−1}p! z† L_p^{n+k+ℓ}(½|z|²)`. -/
theorem proposition_2 (k ℓ p : ℕ) :
    ghcPoly₁ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hz ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) ∧
    ghcPoly₂ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hzDagger ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) :=
  ghc_proposition_2 (𝒮) k ℓ p _

/-- **Proposition 3** [BDeSDeSS09, §4.1.3], p. 11: `(−1)^{p+1}½H_{2p+1,k+ℓ}(X) = H^{(1)} − H^{(2)}`,
`(−1)^{p+1}(i/2)H_{2p+1,k+ℓ}(X|) = H^{(1)} + H^{(2)}`, `H^{(1)} = (−1)^{p+1}¼(H_{2p+1,k+ℓ}(X) + iH_{2p+1,k+ℓ}(X|))`,
`H^{(2)} = (−1)^{p+1}¼(−H_{2p+1,k+ℓ}(X) + iH_{2p+1,k+ℓ}(X|))`. -/
theorem proposition_3 (k ℓ p : ℕ) :
    ghcPoly₁ n k ℓ p - ghcPoly₂ n k ℓ p =
      ((-1 : ℂ) ^ (p + 1) / 2) • (𝒮).gchpOdd (n + k + ℓ) p (smoothOneC (n + n)) ∧
    ghcPoly₁ n k ℓ p + ghcPoly₂ n k ℓ p =
      ((-1 : ℂ) ^ (p + 1) * Complex.I / 2) • (𝒮).gchpOddTw (n + k + ℓ) p (smoothOneC (n + n)) ∧
    ghcPoly₁ n k ℓ p = ((-1 : ℂ) ^ (p + 1) / 4) • ((𝒮).gchpOdd (n + k + ℓ) p (smoothOneC (n + n)) +
      Complex.I • (𝒮).gchpOddTw (n + k + ℓ) p (smoothOneC (n + n))) ∧
    ghcPoly₂ n k ℓ p = ((-1 : ℂ) ^ (p + 1) / 4) • (-(𝒮).gchpOdd (n + k + ℓ) p (smoothOneC (n + n)) +
      Complex.I • (𝒮).gchpOddTw (n + k + ℓ) p (smoothOneC (n + n))) :=
  ghc_proposition_3 (𝒮) k ℓ p _

/-- **Proposition 4** [BDeSDeSS09, §4.1.4], pp. 11–12 (at `p + 1`): `H_{2p+3}^{(1)}P = 4(−½z + ∂_z†)(−½z† + ∂_z)
[H_{2p+1}^{(1)}P]`, `H_{2p+3}^{(2)}P = 4(−½z† + ∂_z)(−½z + ∂_z†)[H_{2p+1}^{(2)}P]`, `H_1^{(1)}P = −½zP`,
`H_1^{(2)}P = −½z†P`, `H_{2p+1}^{(1)}P = 4ᵖ((−½z + ∂_z†)(−½z† + ∂_z))ᵖ[−½zP]`, `H_{2p+1}^{(2)}P = 4ᵖ((−½z† + ∂_z)(−½z + ∂_z†))ᵖ[−½z†P]`. -/
theorem proposition_4 {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ) :
    (𝒮).ghcOdd₁ k ℓ (p + 1) P =
      (4 : ℂ) • (𝒮).gaussShift.hDiracDagger ((𝒮).gaussShift.hDirac ((𝒮).ghcOdd₁ k ℓ p P)) ∧
    (𝒮).ghcOdd₂ k ℓ (p + 1) P =
      (4 : ℂ) • (𝒮).gaussShift.hDirac ((𝒮).gaussShift.hDiracDagger ((𝒮).ghcOdd₂ k ℓ p P)) ∧
    (𝒮).ghcOdd₁ k ℓ 0 P = (-1 / 2 : ℂ) • (𝒮).hz P ∧ (𝒮).ghcOdd₂ k ℓ 0 P = (-1 / 2 : ℂ) • (𝒮).hzDagger P ∧
    (𝒮).ghcOdd₁ k ℓ p P = ((4 : ℂ) ^ p) •
      (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) ^ p) ((-1 / 2 : ℂ) • (𝒮).hz P) ∧
    (𝒮).ghcOdd₂ k ℓ p P = ((4 : ℂ) ^ p) •
      (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) ^ p) ((-1 / 2 : ℂ) • (𝒮).hzDagger P) :=
  ghc_proposition_4 hP p

/-- **Remark 1** [BDeSDeSS09, §4.1.4], p. 12: `−½z + ∂_z†` and `−½z† + ∂_z` are creation operators, raising the
degree by one. -/
theorem remark_1 {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ) :
    (𝒮).gaussShift.hDiracDagger P = (𝒮).ghcOdd₁ k ℓ 0 P ∧ (𝒮).gaussShift.hDirac P = (𝒮).ghcOdd₂ k ℓ 0 P ∧
    (𝒮).gaussShift.hDirac ((𝒮).ghcOdd₁ k ℓ p P) = (𝒮).ghcEven₁ k ℓ p P ∧
    (𝒮).gaussShift.hDiracDagger ((𝒮).ghcEven₁ k ℓ p P) = (1 / 4 : ℂ) • (𝒮).ghcOdd₁ k ℓ (p + 1) P ∧
    (𝒮).gaussShift.hDiracDagger ((𝒮).ghcOdd₂ k ℓ p P) = (𝒮).ghcEven₂ k ℓ p P ∧
    (𝒮).gaussShift.hDirac ((𝒮).ghcEven₂ k ℓ p P) = (1 / 4 : ℂ) • (𝒮).ghcOdd₂ k ℓ (p + 1) P :=
  ghc_remark_1 hP p

/-- **Proposition 5** [BDeSDeSS09, §4.2.1], p. 12: `H_{2p+2,k,ℓ}^{(3)} = (−1)ᵖ(−½z† + ∂_z)(−½z + ∂_z†)[H_{2p,k+ℓ}(X)]
+ (−1)^{p+1}½kH̃_{2p,k+ℓ}(X)`, `H_{2p+2,k,ℓ}^{(4)} = (−1)ᵖ(−½z + ∂_z†)(−½z† + ∂_z)[H_{2p,k+ℓ}(X)] + (−1)^{p+1}½ℓH̃_{2p,k+ℓ}(X)`. -/
theorem proposition_5 (k ℓ p : ℕ) :
    ghcPoly₃ n k ℓ p = ((-1 : ℂ) ^ p) •
        (𝒮).gaussShift.hDirac ((𝒮).gaussShift.hDiracDagger ((𝒮).gchpEven (n + k + ℓ) p (smoothOneC (n + n)))) +
      ((-1 : ℂ) ^ (p + 1) / 2 * k) • (𝒮).radOp (hTildePoly (n + k + ℓ) p) (smoothOneC (n + n)) ∧
    ghcPoly₄ n k ℓ p = ((-1 : ℂ) ^ p) •
        (𝒮).gaussShift.hDiracDagger ((𝒮).gaussShift.hDirac ((𝒮).gchpEven (n + k + ℓ) p (smoothOneC (n + n)))) +
      ((-1 : ℂ) ^ (p + 1) / 2 * ℓ) • (𝒮).radOp (hTildePoly (n + k + ℓ) p) (smoothOneC (n + n)) :=
  ghc_proposition_5 D_smoothOneC k ℓ p

/-- **Proposition 6** [BDeSDeSS09, §4.2.2], p. 13: `H_{2p+2,k,ℓ}^{(3)} = (−1)^{p−1}2^{p−1}p!((β + k)L_p^{n+k+ℓ} −
½z†zL_p^{n+k+ℓ+1})`, `H_{2p+2,k,ℓ}^{(4)} = (−1)^{p−1}2^{p−1}p!((n − β + ℓ)L_p^{n+k+ℓ} − ½zz†L_p^{n+k+ℓ+1})`, at `½|z|²`. -/
theorem proposition_6 (k ℓ p : ℕ) :
    ghcPoly₃ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n))))
          ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hz ((𝒮).radOp (lagC ((n + k + ℓ : ℕ) + 1) p) (smoothOneC (n + n))))) ∧
    ghcPoly₄ n k ℓ p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
          (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) ((𝒮).radOp (lagC (n + k + ℓ : ℕ) p) (smoothOneC (n + n)))) -
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (lagC ((n + k + ℓ : ℕ) + 1) p) (smoothOneC (n + n))))) :=
  ghc_proposition_6 (𝒮) k ℓ p _

/-- **Remark 2** [BDeSDeSS09, §4.2.2], p. 14: `H_{2p+2,k,ℓ}^{(3)} = z†zK_{2p,k+ℓ} + (−1)^{p+1}½(β + k)H̃_{2p,k+ℓ}`,
`H_{2p+2,k,ℓ}^{(4)} = zz†K_{2p,k+ℓ} + (−1)^{p+1}½(n − β + ℓ)H̃_{2p,k+ℓ}`, `K_{2p,k+ℓ} = (−1)ᵖ2^{p−2}p!L_p^{n+k+ℓ+1}(½|z|²)`. -/
theorem remark_2 (k ℓ p : ℕ) :
    ghcPoly₃ n k ℓ p = (𝒮).hzDagger ((𝒮).hz ((𝒮).radOp (kTildePoly (n + k + ℓ) p) (smoothOneC (n + n)))) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • ((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n))))
        ((𝒮).radOp (hTildePoly (n + k + ℓ) p) (smoothOneC (n + n))) ∧
    ghcPoly₄ n k ℓ p = (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (kTildePoly (n + k + ℓ) p) (smoothOneC (n + n)))) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) ((𝒮).radOp (hTildePoly (n + k + ℓ) p) (smoothOneC (n + n))) ∧
    kTildePoly (n + k + ℓ) p = C ((-1 : ℂ) ^ p * 2 ^ p * p.factorial / 4) * lagC ((n + k + ℓ : ℕ) + 1) p :=
  ⟨rfl, rfl, rfl⟩

/-- **Proposition 7** [BDeSDeSS09, §4.2.3], p. 14: `(−1)^{p+1}¼H_{2p+2,k+ℓ}(X) = H_{2p+2,k,ℓ}^{(3)} + H_{2p+2,k,ℓ}^{(4)}`. -/
theorem proposition_7 (k ℓ p : ℕ) :
    ghcPoly₃ n k ℓ p + ghcPoly₄ n k ℓ p =
      ((-1 : ℂ) ^ (p + 1) / 4) • (𝒮).gchpEven (n + k + ℓ) (p + 1) (smoothOneC (n + n)) :=
  ghc_proposition_7 (𝒮) k ℓ p _

/-- **[BDeSDeSS09, §4]**, p. 9: the odd types are mutually adjoint and the even ones self-adjoint,
`(H_{2p+1,k,ℓ}^{(1)})† = H_{2p+1,k,ℓ}^{(2)}`, `(H_{2p+2,k,ℓ}^{(3)})† = H_{2p+2,k,ℓ}^{(3)}`, `(H_{2p+2,k,ℓ}^{(4)})† = H_{2p+2,k,ℓ}^{(4)}`. -/
theorem section_4_adjoint (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (ghcPoly₁ n k ℓ p ξ) = ghcPoly₂ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₂ n k ℓ p ξ) = ghcPoly₁ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₃ n k ℓ p ξ) = ghcPoly₃ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₄ n k ℓ p ξ) = ghcPoly₄ n k ℓ p ξ :=
  ⟨(cliffordDagger_ghcPoly_odd k ℓ p ξ).1, (cliffordDagger_ghcPoly_odd k ℓ p ξ).2,
    (cliffordDagger_ghcPoly_even k ℓ p ξ).1, (cliffordDagger_ghcPoly_even k ℓ p ξ).2⟩

/-- **Remark 3** [BDeSDeSS09, §4.2.3], p. 15, for `n ≥ 1`: the difference `H_{2p+2,k,ℓ}^{(3)} − H_{2p+2,k,ℓ}^{(4)}` is no
combination of the generalized Clifford–Hermite polynomials, which are scalars at the origin while the difference
is not; its coefficientwise conjugate is `−(H^{(3)} − H^{(4)}) + (−1)^{p+1}(k − ℓ)H̃_{2p,k+ℓ}`, so it is purely imaginary
exactly when `k = ℓ` (as printed, "not purely imaginary", *Errata*). -/
theorem remark_3 (hn : 0 < n) (k ℓ p : ℕ) :
    (∀ c : ℂ, ghcPoly₃ n k ℓ p 0 - ghcPoly₄ n k ℓ p 0 ≠ c • cliffordC (n + n) 1) ∧
    (∀ ξ, conjCoordLin n (ghcPoly₃ n k ℓ p ξ - ghcPoly₄ n k ℓ p ξ) =
      -(ghcPoly₃ n k ℓ p ξ - ghcPoly₄ n k ℓ p ξ) + ((-1 : ℂ) ^ (p + 1) * ((k : ℂ) - ℓ)) •
        (𝒮).radOp (hTildePoly (n + k + ℓ) p) (smoothOneC (n + n)) ξ) ∧
    ((∀ ξ, IsPurelyImaginary n (ghcPoly₃ n k ℓ p ξ - ghcPoly₄ n k ℓ p ξ)) ↔ k = ℓ) :=
  ⟨ghcPoly_sub_zero_ne_scalar hn k ℓ p, conjCoordLin_ghcPoly_sub k ℓ p, isPurelyImaginary_ghcPoly_sub_iff k ℓ p⟩

/-- **Proposition 8** [BDeSDeSS09, §4.2.4], pp. 15–16 (at `p + 1`): `H_{2p+4}^{(3)}P = 4(−½z† + ∂_z)(−½z + ∂_z†)
[H_{2p+2}^{(3)}P]`, …, the closed forms from `H_2^{(3)}P = (−½z† + ∂_z)[−½zP] = (¼z†z − ½(β + k))P` and
`H_2^{(4)}P = (−½z + ∂_z†)[−½z†P] = (¼zz† − ½(n − β + ℓ))P`. -/
theorem proposition_8 {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ) :
    (𝒮).ghcEven₁ k ℓ (p + 1) P =
      (4 : ℂ) • (𝒮).gaussShift.hDirac ((𝒮).gaussShift.hDiracDagger ((𝒮).ghcEven₁ k ℓ p P)) ∧
    (𝒮).ghcEven₂ k ℓ (p + 1) P =
      (4 : ℂ) • (𝒮).gaussShift.hDiracDagger ((𝒮).gaussShift.hDirac ((𝒮).ghcEven₂ k ℓ p P)) ∧
    (𝒮).ghcEven₁ k ℓ p P = ((4 : ℂ) ^ p) • (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) ^ p)
      ((𝒮).gaussShift.hDirac ((-1 / 2 : ℂ) • (𝒮).hz P)) ∧
    (𝒮).ghcEven₂ k ℓ p P = ((4 : ℂ) ^ p) • (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) ^ p)
      ((𝒮).gaussShift.hDiracDagger ((-1 / 2 : ℂ) • (𝒮).hzDagger P)) ∧
    (𝒮).gaussShift.hDirac ((-1 / 2 : ℂ) • (𝒮).hz P) =
      (1 / 4 : ℂ) • (𝒮).hzDagger ((𝒮).hz P) - (1 / 2 : ℂ) • ((𝒮).spinEuler P + (k : ℂ) • P) ∧
    (𝒮).gaussShift.hDirac ((-1 / 2 : ℂ) • (𝒮).hz P) = (𝒮).ghcEven₁ k ℓ 0 P ∧
    (𝒮).gaussShift.hDiracDagger ((-1 / 2 : ℂ) • (𝒮).hzDagger P) =
      (1 / 4 : ℂ) • (𝒮).hz ((𝒮).hzDagger P) -
        (1 / 2 : ℂ) • (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler) P + (ℓ : ℂ) • P) ∧
    (𝒮).gaussShift.hDiracDagger ((-1 / 2 : ℂ) • (𝒮).hzDagger P) = (𝒮).ghcEven₂ k ℓ 0 P :=
  ghc_proposition_8 hP p

/-- **Proposition 9** [BDeSDeSS09, §4.2.5], p. 16: `H_{2p+2}^{(3)}P = (−½z† + ∂_z)[H_{2p+1}^{(1)}P]`,
`H_{2p+2}^{(4)}P = (−½z + ∂_z†)[H_{2p+1}^{(2)}P]`, `H_{2p+3}^{(1)}P = 4(−½z + ∂_z†)[H_{2p+2}^{(3)}P]`,
`H_{2p+3}^{(2)}P = 4(−½z† + ∂_z)[H_{2p+2}^{(4)}P]`. -/
theorem proposition_9 {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ) :
    (𝒮).ghcEven₁ k ℓ p P = (𝒮).gaussShift.hDirac ((𝒮).ghcOdd₁ k ℓ p P) ∧
    (𝒮).ghcEven₂ k ℓ p P = (𝒮).gaussShift.hDiracDagger ((𝒮).ghcOdd₂ k ℓ p P) ∧
    (𝒮).ghcOdd₁ k ℓ (p + 1) P = (4 : ℂ) • (𝒮).gaussShift.hDiracDagger ((𝒮).ghcEven₁ k ℓ p P) ∧
    (𝒮).ghcOdd₂ k ℓ (p + 1) P = (4 : ℂ) • (𝒮).gaussShift.hDirac ((𝒮).ghcEven₂ k ℓ p P) :=
  ghc_proposition_9 hP p

/-! §§5, 7: the mother wavelets -/

section Wavelets

variable {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}
  (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
  (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂)
include hQ₁ hQ₁m hQ₂ hQ₂m

/-- **[BDeSDeSS09, §5], p. 16, and §7, pp. 21–23**: the mother wavelets `ψ_{2p+1,k,ℓ}^{(1)} = ∂_z†Δᵖ(e^{−|z|²/2}P_{k,ℓ})
= e^{−|z|²/2}H_{2p+1,k,ℓ}^{(1)}P_{k,ℓ}`, …, `ψ^{(1)} = 4ᵖ∂_z†(∂_z∂_z†)ᵖ(e^{−|z|²/2}P)`, …,
`ψ_{2p+2,k,ℓ}^{(3)} = 4ᵖ(∂_z∂_z†)^{p+1}(e^{−|z|²/2}P)`, `ψ_{2p+2,k,ℓ}^{(4)} = 4ᵖ(∂_z†∂_z)^{p+1}(e^{−|z|²/2}P)`. -/
theorem section_5_mother_wavelets (hP : (𝒮).IsHSphericalMonogenic (realizeC Q₁ Q₂) k ℓ) (p : ℕ) :
    (toSmoothC (ghcWavelet₁ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcOdd₁ k ℓ p (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₂ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcOdd₂ k ℓ p (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₃ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcEven₁ k ℓ p (realizeC Q₁ Q₂)) ∧
      toSmoothC (ghcWavelet₄ Q₁ Q₂ k ℓ p) = gaussianMulC _ ((𝒮).ghcEven₂ k ℓ p (realizeC Q₁ Q₂))) ∧
    (ghcWavelet₁ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • ((𝔚).hDiracDagger * ((𝔚).hDirac * (𝔚).hDiracDagger) ^ p)
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      ghcWavelet₂ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • ((𝔚).hDirac * ((𝔚).hDiracDagger * (𝔚).hDirac) ^ p)
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      ghcWavelet₃ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • (((𝔚).hDirac * (𝔚).hDiracDagger) ^ (p + 1))
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) ∧
      ghcWavelet₄ Q₁ Q₂ k ℓ p = ((4 : ℂ) ^ p) • (((𝔚).hDiracDagger * (𝔚).hDirac) ^ (p + 1))
        (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
    toSmoothC (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) = gaussianMulC _ (realizeC Q₁ Q₂) :=
  ⟨toSmoothC_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m hP p, ghcWavelet_eq_four_pow p,
    toSmoothC_gaussRealize hQ₁ hQ₁m hQ₂ hQ₂m⟩

/-- **[BDeSDeSS09, §5], p. 17, and §7, pp. 21–24: zero momentum**, `∫ψ = 0` for the four types. -/
theorem section_5_zero_momentum (p : ℕ) :
    ∫ x, ghcWavelet₁ Q₁ Q₂ k ℓ p x = 0 ∧ ∫ x, ghcWavelet₂ Q₁ Q₂ k ℓ p x = 0 ∧
      ∫ x, ghcWavelet₃ Q₁ Q₂ k ℓ p x = 0 ∧ ∫ x, ghcWavelet₄ Q₁ Q₂ k ℓ p x = 0 :=
  integral_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m p

/-- **(14)** [BDeSDeSS09, §5], p. 17, and **(17)** §7.2, p. 23, with types two and four:
`F[ψ^{(1)}](w) = (−1)^{p+k+ℓ}(i^{k+ℓ+1}/2) w|w|^{2p}e^{−|w|²/2}P_{k,ℓ}(w)`, …,
`F[ψ^{(3)}](w) = (−1)^{p+1}((−i)^{k+ℓ}/4)|w|^{2p}e^{−|w|²/2}w†wP_{k,ℓ}(w)`, …. -/
theorem equation_14_17 (hn : 0 < n) (p : ℕ) :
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
        (-1) ^ (p + k + ℓ) * Complex.I ^ (k + ℓ + 1) / 2 :=
  unitaryFourier_ghcWavelet hQ₁ hQ₁m hQ₂ hQ₂m hn p

/-- **[BDeSDeSS09, §5], p. 17**: `F[e^{−|X|²/2}P_{k,ℓ}] = (−i)^{k+ℓ}e^{−|X|²/2}P_{k,ℓ}`, used for (14). -/
theorem section_5_fourier_gaussian (hn : 0 < n) :
    unitaryFourier _ _ (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((-Complex.I) ^ (k + ℓ)) • gaussRealize (n + n) Q₁ Q₂ (k + ℓ) :=
  unitaryFourier_gaussRealize hQ₁ hQ₁m hQ₂ hQ₂m (by omega)

/-- **[BDeSDeSS09, §5], pp. 17–18, and §7, pp. 21–24: the vanishing moments** `∫ P_q(z, z†)†ψ dV = 0` for every
polynomial `P_q` of degree `q < 2p + 1` (and `q < 2p + 2` for types three and four). -/
theorem section_5_vanishing_moments (p : ℕ) {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : PolyLE f d) :
    (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₁ Q₁ Q₂ k ℓ p x) = 0) ∧
      (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₂ Q₁ Q₂ k ℓ p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₃ Q₁ Q₂ k ℓ p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (ghcWavelet₄ Q₁ Q₂ k ℓ p x) = 0) :=
  integral_ghcWavelet_moments hQ₁ hQ₁m hQ₂ hQ₂m p hf

/-- **[BDeSDeSS09, §§6–7], pp. 20–23: the admissibility constants**: for `n ≥ 1`, `|𝓕ψ^{(i)}(u)|²/|u|^{2n}` is integrable
and `C_ψ = ∫ |𝓕ψ(u)|²/|u|^{2n} du` (the paper's `C_{(1)}`, `C_{(3)}` divided by `(−2i)ⁿ`) is
`(2π)^{2n}(2p + k + ℓ)!/8 ∫_{S^{2n−1}} |ξP(ξ)|² dσ` for type one, with `ξ†P(ξ)` for type two, and
`(2π)^{2n}(2p + k + ℓ + 1)!/32 ∫ |ξ†ξP(ξ)|² dσ`, `… |ξξ†P(ξ)|² …` for types three and four. -/
theorem section_6_admissibility (hn : 0 < n) (p : ℕ) :
    (Integrable (fun u : EuclideanSpace ℝ (Fin (n + n)) => ‖𝓕 (ghcWavelet₁ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) = (2 * Real.pi) ^ (n + n) *
        ((2 * p + k + ℓ).factorial / 8) * ∫ ω, ‖(𝒮).hz (realizeC Q₁ Q₂) ω‖ ^ 2 ∂sphereMeasure (n + n)) ∧
    (Integrable (fun u : EuclideanSpace ℝ (Fin (n + n)) => ‖𝓕 (ghcWavelet₂ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₂ Q₁ Q₂ k ℓ p) = (2 * Real.pi) ^ (n + n) *
        ((2 * p + k + ℓ).factorial / 8) * ∫ ω, ‖(𝒮).hzDagger (realizeC Q₁ Q₂) ω‖ ^ 2 ∂sphereMeasure (n + n)) ∧
    (Integrable (fun u : EuclideanSpace ℝ (Fin (n + n)) => ‖𝓕 (ghcWavelet₃ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₃ Q₁ Q₂ k ℓ p) = (2 * Real.pi) ^ (n + n) *
        ((2 * p + k + ℓ + 1).factorial / 32) *
          ∫ ω, ‖(𝒮).hzDagger ((𝒮).hz (realizeC Q₁ Q₂)) ω‖ ^ 2 ∂sphereMeasure (n + n)) ∧
    (Integrable (fun u : EuclideanSpace ℝ (Fin (n + n)) => ‖𝓕 (ghcWavelet₄ Q₁ Q₂ k ℓ p) u‖ ^ 2 / ‖u‖ ^ (n + n)) ∧
      cliffordSpinAdmissibility (n + n) (ghcWavelet₄ Q₁ Q₂ k ℓ p) = (2 * Real.pi) ^ (n + n) *
        ((2 * p + k + ℓ + 1).factorial / 32) *
          ∫ ω, ‖(𝒮).hz ((𝒮).hzDagger (realizeC Q₁ Q₂)) ω‖ ^ 2 ∂sphereMeasure (n + n)) :=
  ghcWavelet_admissibility hQ₁ hQ₁m hQ₂ hQ₂m hn p

/-- **[BDeSDeSS09, §6], pp. 19–21, and §7: the Parseval formula for scalar signals**: for `n ≥ 1` and scalar
Schwartz signals `g₁`, `g₂`, `∫_{Ũ(n)} ∫_{ℝ^{2n}} ∫₀^∞ (T_{(i)}[g₁], T_{(i)}[g₂]) da/a^{2n+1} dV(B) ds = C_ψ ∫ (g₁, g₂) dV`,
`(λ, μ) = [λ†μ]₀`, `ds` the Haar measure of `Ũ(n)`; types one and three (two and four alike). -/
theorem section_6_parseval (hn : 0 < n) (p : ℕ) {g₁ g₂ : CliffordSchwartz (n + n)} (h₁ : IsScalarSignal g₁)
    (h₂ : IsScalarSignal g₂) :
    (∫ s, (∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (n + n + 1))⁻¹ : ℝ) • cliffordPairingC (n + n)
        (cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) g₁ a b s)
        (cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) g₂ a b s) ∅) ∂unitarySpinHaar n =
      cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) • ∫ x, cliffordPairingC (n + n) (g₁ x) (g₂ x) ∅) ∧
    (∫ s, (∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (n + n + 1))⁻¹ : ℝ) • cliffordPairingC (n + n)
        (cliffordSpinWaveletTransform (ghcWavelet₃ Q₁ Q₂ k ℓ p) g₁ a b s)
        (cliffordSpinWaveletTransform (ghcWavelet₃ Q₁ Q₂ k ℓ p) g₂ a b s) ∅) ∂unitarySpinHaar n =
      cliffordSpinAdmissibility (n + n) (ghcWavelet₃ Q₁ Q₂ k ℓ p) • ∫ x, cliffordPairingC (n + n) (g₁ x) (g₂ x) ∅) :=
  ⟨integral_integral_scalar_cliffordSpinWaveletTransform_pairing hn (ghcWavelet_admissibility hQ₁ hQ₁m hQ₂ hQ₂m hn p).1.1 h₁ h₂,
    integral_integral_scalar_cliffordSpinWaveletTransform_pairing hn (ghcWavelet_admissibility hQ₁ hQ₁m hQ₂ hQ₂m hn p).2.2.1.1 h₁ h₂⟩

/-- **[BDeSDeSS09, §§6–7], pp. 19–24: the isometries for scalar signals**: for `n ≥ 1` and a scalar Schwartz signal
`g`, `∫_{Ũ(n)} ∫ ∫₀^∞ |T_{(i)}[g]|² da/a^{2n+1} dV(B) ds = C_ψ^{(i)} ∫ |g|²`, `i = 1, …, 4`. -/
theorem section_7_isometry (hn : 0 < n) (p : ℕ) {g : CliffordSchwartz (n + n)} (hg : IsScalarSignal g) :
    (∫⁻ s, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) g a b s‖ ^ 2)) ∂unitarySpinHaar n =
      ENNReal.ofReal (cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) * ∫ x, ‖g x‖ ^ 2)) ∧
    (∫⁻ s, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (ghcWavelet₂ Q₁ Q₂ k ℓ p) g a b s‖ ^ 2)) ∂unitarySpinHaar n =
      ENNReal.ofReal (cliffordSpinAdmissibility (n + n) (ghcWavelet₂ Q₁ Q₂ k ℓ p) * ∫ x, ‖g x‖ ^ 2)) ∧
    (∫⁻ s, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (ghcWavelet₃ Q₁ Q₂ k ℓ p) g a b s‖ ^ 2)) ∂unitarySpinHaar n =
      ENNReal.ofReal (cliffordSpinAdmissibility (n + n) (ghcWavelet₃ Q₁ Q₂ k ℓ p) * ∫ x, ‖g x‖ ^ 2)) ∧
    (∫⁻ s, (∫⁻ b, ∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (n + n + 1))⁻¹ *
        ‖cliffordSpinWaveletTransform (ghcWavelet₄ Q₁ Q₂ k ℓ p) g a b s‖ ^ 2)) ∂unitarySpinHaar n =
      ENNReal.ofReal (cliffordSpinAdmissibility (n + n) (ghcWavelet₄ Q₁ Q₂ k ℓ p) * ∫ x, ‖g x‖ ^ 2)) :=
  have h := ghcWavelet_admissibility hQ₁ hQ₁m hQ₂ hQ₂m hn p
  ⟨lintegral_norm_sq_scalar_cliffordSpinWaveletTransform hn h.1.1 hg, lintegral_norm_sq_scalar_cliffordSpinWaveletTransform hn h.2.1.1 hg,
    lintegral_norm_sq_scalar_cliffordSpinWaveletTransform hn h.2.2.1.1 hg, lintegral_norm_sq_scalar_cliffordSpinWaveletTransform hn h.2.2.2.1 hg⟩

/-- **[BDeSDeSS09, §6], p. 21: the reconstruction formula**, weakly, for scalar Schwartz signals `f`, `g`, `n ≥ 1`,
`C_ψ ≠ 0`: `C_ψ^{−1} ∫_{Ũ(n)} ∫ ∫₀^∞ [(∫ g† ψ^{a,B,s}) T_{(1)}[f](a, B, s)]₀ da/a^{2n+1} dV(B) ds = ∫ [g† f]₀`. -/
theorem section_6_reconstruction (hn : 0 < n) (p : ℕ) (hC : cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) ≠ 0)
    {f g : CliffordSchwartz (n + n)} (hf : IsScalarSignal f) (hg : IsScalarSignal g) :
    (cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p))⁻¹ • ∫ s, (∫ b, ∫ a in Set.Ioi (0 : ℝ),
        ((a ^ (n + n + 1))⁻¹ : ℝ) • cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger (n + n) (g x))
          (cliffordSpinWaveletFamily (ghcWavelet₁ Q₁ Q₂ k ℓ p) a b s x))
          (cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) f a b s) ∅) ∂unitarySpinHaar n =
      ∫ x, cliffordPairingC (n + n) (g x) (f x) ∅ :=
  scalar_cliffordSpinWaveletTransform_reconstruction hn (ghcWavelet_admissibility hQ₁ hQ₁m hQ₂ hQ₂m hn p).1.1 hC hf hg

end Wavelets

/-- **[BDeSDeSS09, §5], p. 19, corrected: the mother wavelets are not `Ũ(n)`-invariant**: for `n ≥ 1` and every `p`
there are an `h`-spherical monogenic `P_{0,0}` (the constant `e₁`) and `s ∈ Ũ(n)` (`s = s_J²`) with
`H(s)[ψ_{2p+1,0,0}^{(1)}] = −ψ_{2p+1,0,0}^{(1)} ≠ ψ_{2p+1,0,0}^{(1)}`, `ψ^{(1)} ≠ 0`. -/
theorem section_5_noninvariance (hn : 0 < n) (p : ℕ) :
    ∃ Q₁ Q₂ : CliffordPolynomial (n + n), Q₁ ∈ homogeneousCliffordSubmodule (n + n) (0 + 0) ∧
      PolynomialMonogenic Q₁ ∧ Q₂ ∈ homogeneousCliffordSubmodule (n + n) (0 + 0) ∧ PolynomialMonogenic Q₂ ∧
      (𝒮).IsHSphericalMonogenic (realizeC Q₁ Q₂) 0 0 ∧
      ∃ (s : EuclideanCliffordAlgebra (n + n)) (hs : s ∈ unitarySpin n),
        toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p) ≠ 0 ∧
        smoothSpinH ⟨s, hs.1⟩ (toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p)) = -toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p) ∧
        smoothSpinH ⟨s, hs.1⟩ (toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p)) ≠ toSmoothC (ghcWavelet₁ Q₁ Q₂ 0 0 p) :=
  exists_unitarySpin_smoothSpinH_ghcWavelet₁_ne hn p

/-- **[BDeSDeSS09, §5], p. 17, and §7.2, p. 22**: `ψ^{(1)} = (−1)ᵖ¼∂_X^{2p+1}(e^{−|z|²/2}P) + (−1)ᵖ(i/4)∂_{X|}^{2p+1}
(e^{−|z|²/2}P)`, and `ψ^{(3)} = (−1)^{p+1}⅛∂_X^{2p+2}(e^{−|z|²/2}P) + (−1)^{p+1}(i/8)∂_X^{2p+1}∂_{X|}(e^{−|z|²/2}P)`, with
types two and four. -/
theorem section_5_dirac (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ) :
    ghcWavelet₁ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ p / 4) • (((𝔚).dirac ^ (2 * p + 1) +
      Complex.I • (𝔚).twistedDirac ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
    ghcWavelet₂ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ p / 4) • ((-(𝔚).dirac ^ (2 * p + 1) +
      Complex.I • (𝔚).twistedDirac ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
    ghcWavelet₃ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ (p + 1) / 8) • (((𝔚).dirac ^ (2 * p + 2) +
      Complex.I • ((𝔚).dirac ^ (2 * p + 1) * (𝔚).twistedDirac)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) ∧
    ghcWavelet₄ Q₁ Q₂ k ℓ p = ((-1 : ℂ) ^ (p + 1) / 8) • (((𝔚).dirac ^ (2 * p + 2) -
      Complex.I • ((𝔚).dirac ^ (2 * p + 1) * (𝔚).twistedDirac)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) :=
  ghcWavelet_eq_dirac p

/-! §8: final remarks -/

/-- **[BDeSDeSS09, §8], p. 24**: the generalized Clifford–Hermite wavelets `ψ_{r,k+ℓ}(X) = (−1)^r∂_X^r(e^{−|X|²/2}P_{k+ℓ})`
(here [BS01b]'s wavelets of `Q₁` and `Q₂`, `P_{k+ℓ} = Q₁ + iQ₂`) and `ψ_{r,k+ℓ}(X|)` refine into the Hermitean ones:
`ψ_{2p+1,k+ℓ}(X) = (−1)^{p−1}2(ψ^{(1)} − ψ^{(2)})`, `ψ_{2p+1,k+ℓ}(X|) = (−1)^{p−1}(2/i)(ψ^{(1)} + ψ^{(2)})`,
`ψ_{2p+2,k+ℓ}(X) = ψ_{2p+2,k+ℓ}(X|) = (−1)^{p−1}4(ψ^{(3)} + ψ^{(4)})`. -/
theorem section_8_wavelets (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p r : ℕ) :
    ((-(𝔚).dirac) ^ r) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      genCliffordHermiteWaveletSchwartz (n + n) Q₁ (k + ℓ) r +
        Complex.I • genCliffordHermiteWaveletSchwartz (n + n) Q₂ (k + ℓ) r ∧
    ((-(𝔚).dirac) ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((2 : ℂ) * (-1) ^ (p + 1)) • (ghcWavelet₁ Q₁ Q₂ k ℓ p - ghcWavelet₂ Q₁ Q₂ k ℓ p) ∧
    ((-(𝔚).twistedDirac) ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((2 / Complex.I) * (-1) ^ (p + 1)) • (ghcWavelet₁ Q₁ Q₂ k ℓ p + ghcWavelet₂ Q₁ Q₂ k ℓ p) ∧
    ((-(𝔚).dirac) ^ (2 * p + 2)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((4 : ℂ) * (-1) ^ (p + 1)) • (ghcWavelet₃ Q₁ Q₂ k ℓ p + ghcWavelet₄ Q₁ Q₂ k ℓ p) ∧
    ((-(𝔚).twistedDirac) ^ (2 * p + 2)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ)) =
      ((4 : ℂ) * (-1) ^ (p + 1)) • (ghcWavelet₃ Q₁ Q₂ k ℓ p + ghcWavelet₄ Q₁ Q₂ k ℓ p) :=
  ⟨neg_dirac_pow_gaussRealize _ r, ghcWavelet_euclidean p⟩

/-- **[BDeSDeSS09, §8], pp. 24–25**: the generalized Hermitean Clifford–Hermite transforms refine the generalized
Clifford–Hermite transforms `T_{r,k+ℓ}` of `ψ_{r,k+ℓ}(X) = (−1)^r∂_X^r(e^{−|X|²/2}P)`:
`T_{2p+1,k+ℓ}[g] = (−1)^{p−1}2(T_{(1)}[g] − T_{(2)}[g])`, `T_{2p+2,k+ℓ}[g] = 4(−1)^{p−1}(T_{(3)}[g] + T_{(4)}[g])`. -/
theorem section_8_refinement (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ) (g : CliffordSchwartz (n + n)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + n))) (s : spinGroup (euclideanQuadraticForm (n + n))) :
    cliffordSpinWaveletTransform (((-(𝔚).dirac) ^ (2 * p + 1)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) g a b s =
        ((2 : ℂ) * (-1) ^ (p + 1)) • (cliffordSpinWaveletTransform (ghcWavelet₁ Q₁ Q₂ k ℓ p) g a b s -
          cliffordSpinWaveletTransform (ghcWavelet₂ Q₁ Q₂ k ℓ p) g a b s) ∧
      cliffordSpinWaveletTransform (((-(𝔚).dirac) ^ (2 * p + 2)) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) g a b s =
        ((4 : ℂ) * (-1) ^ (p + 1)) • (cliffordSpinWaveletTransform (ghcWavelet₃ Q₁ Q₂ k ℓ p) g a b s +
          cliffordSpinWaveletTransform (ghcWavelet₄ Q₁ Q₂ k ℓ p) g a b s) :=
  ghcCWT_refines p g ha b s

/-- **[BDeSDeSS09, §8], p. 24: the admissibility constants** `C_{r,t} = (2π)^{2n}(r + t − 1)!/2 ∫_{S^{2n−1}} |P_t|² dσ` of
the generalized Clifford–Hermite wavelets `ψ_{r,t}(X) = (−1)^r∂_X^r(e^{−|X|²/2}P_t)`, `t = k + ℓ`, `r + t ≥ 1`, `n ≥ 1`. -/
theorem section_8_admissibility (hn : 0 < n) {Q₁ Q₂ : CliffordPolynomial (n + n)} {k ℓ : ℕ}
    (hQ₁ : Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₁m : PolynomialMonogenic Q₁)
    (hQ₂ : Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ)) (hQ₂m : PolynomialMonogenic Q₂) (r : ℕ)
    (hr : 0 < r + (k + ℓ)) :
    cliffordSpinAdmissibility (n + n) (((-(𝔚).dirac) ^ r) (gaussRealize (n + n) Q₁ Q₂ (k + ℓ))) =
      (2 * Real.pi) ^ (n + n) * ((r + k + ℓ - 1).factorial / 2) * ∫ ω, ‖realizeC Q₁ Q₂ ω‖ ^ 2 ∂sphereMeasure (n + n) :=
  cliffordSpinAdmissibility_neg_dirac_pow_gaussRealize hn hQ₁ hQ₁m hQ₂ hQ₂m r hr

/-- **(15)** [BDeSDeSS09, §5], p. 19: `F[ψ^{a,B,s}](W) = aⁿ e^{−i⟨W, B⟩} s F[ψ](a s̄Ws) s̄` for `a > 0` and a spin element `s`,
`ψ^{a,B,s}(X) = a^{−n} s ψ(s̄(X − B)s/a) s̄`. -/
theorem equation_15 (ψ : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin (n + n))) (s : spinGroup (euclideanQuadraticForm (n + n))) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordHat (cliffordSpinWaveletFamily ψ a b s) ξ = Complex.exp (-(Complex.I * inner ℝ ξ b)) •
      ((a ^ n : ℝ) • cliffordSpinConj s (cliffordHat ψ (a • (spinSandwich s).symm ξ))) :=
  cliffordHat_cliffordSpinWaveletFamily_herm ψ ha b s ξ

/-- **(16)** [BDeSDeSS09, §6], p. 19: `T[g](a, B, s) = aⁿ(2π)^{−2n} F[s (ψ̂(a s̄Ws))† s̄ ĝ(W)](−B)` for Schwartz `ψ`, `g`. -/
theorem equation_16 (ψ g : CliffordSchwartz (n + n)) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n)))
    (s : spinGroup (euclideanQuadraticForm (n + n))) :
    cliffordSpinWaveletTransform ψ g a b s = ((a ^ n / (2 * Real.pi) ^ (n + n) : ℝ)) • cliffordHat (fun ξ =>
      cliffordCoordMul (cliffordSpinConj s (cliffordDagger (n + n) (cliffordHat ψ (a • (spinSandwich s).symm ξ))))
        (cliffordHat g ξ)) (-b) :=
  cliffordSpinWaveletTransform_eq_cliffordHat_herm ψ g ha b s

/-- **[BDeSDeSS09, §6]: the Haar measure `ds` of `Ũ(n)`** is carried by `Ũ(n)` and averages over the unit sphere,
`∫_{Ũ(n)} ∫₀^∞ h(a s̄ξs) da/a ds = ∫ h(u)/|u|^{2n} du` for `ξ ≠ 0`, `n ≥ 1` (the substitution `sξs̄ = η` of p. 20). -/
theorem section_6_haar (hn : 0 < n) {h : EuclideanSpace ℝ (Fin (n + n)) → ENNReal} (hh : Measurable h)
    {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    (∀ᵐ s : spinGroup (euclideanQuadraticForm (n + n)) ∂unitarySpinHaar n,
      (s : EuclideanCliffordAlgebra (n + n)) ∈ unitarySpin n) ∧
    ∫⁻ s, (∫⁻ a in Set.Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (rotationAct (spinRotation s)).symm ξ)) ∂unitarySpinHaar n =
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ (n + n))⁻¹ * h u :=
  ⟨ae_unitarySpinHaar_mem, lintegral_unitarySpinHaar_Ioi hn hh hξ⟩

/-! Errata -/

/-- **[BDeSDeSS09, §6], p. 21, and §7.2, p. 23, as printed, are false**: "`C_{(1)} = (2π)^{2n}/8 (−2i)ⁿ(2p + k + ℓ)!
∫_{S^{2n−1}} |P_{k,ℓ}(Ξ, Ξ†)|² dS(Ω)`" and "`C_{(3)} = (2π)^{2n}/32 (−2i)ⁿ(2p + k + ℓ + 1)! ∫_{S^{2n−1}} |P_{k,ℓ}(Ξ, Ξ†)|² dS(Ω)`"
(here divided by `(−2i)ⁿ`, `C_ψ = C_{(i)}/(−2i)ⁿ`) fail for `n = 1`, `k = ℓ = 0`, `p = 0` and `P = 𝔣₁` (`Q₁ = ½e₁`,
`Q₂ = −½e₂`): `zP = 0`, so `C_ψ = 0` for both types, while the printed values are positive; the paper's own
computation gives `∫ |ΞP(Ξ)|² dS` and `∫ |Ξ†ΞP(Ξ)|² dS` (`section_6_admissibility`). -/
theorem section_6_admissibility_printed :
    (¬ ∀ (n : ℕ) (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ), 0 < n →
      Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ) → PolynomialMonogenic Q₁ →
      Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ) → PolynomialMonogenic Q₂ →
      (smoothDiracWeylC (n + n)).IsHSphericalMonogenic (realizeC Q₁ Q₂) k ℓ →
      cliffordSpinAdmissibility (n + n) (ghcWavelet₁ Q₁ Q₂ k ℓ p) = (2 * Real.pi) ^ (n + n) *
        ((2 * p + k + ℓ).factorial / 8) * ∫ ω, ‖realizeC Q₁ Q₂ ω‖ ^ 2 ∂sphereMeasure (n + n)) ∧
    (¬ ∀ (n : ℕ) (Q₁ Q₂ : CliffordPolynomial (n + n)) (k ℓ p : ℕ), 0 < n →
      Q₁ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ) → PolynomialMonogenic Q₁ →
      Q₂ ∈ homogeneousCliffordSubmodule (n + n) (k + ℓ) → PolynomialMonogenic Q₂ →
      (smoothDiracWeylC (n + n)).IsHSphericalMonogenic (realizeC Q₁ Q₂) k ℓ →
      cliffordSpinAdmissibility (n + n) (ghcWavelet₃ Q₁ Q₂ k ℓ p) = (2 * Real.pi) ^ (n + n) *
        ((2 * p + k + ℓ + 1).factorial / 32) * ∫ ω, ‖realizeC Q₁ Q₂ ω‖ ^ 2 ∂sphereMeasure (n + n)) :=
  have ⟨_, _, h₁, h₁m, h₂, h₂m, hP, h⟩ := exists_ghcWavelet_admissibility_eq_zero
  ⟨fun H => (h 0).2.2.1.ne' ((H 1 _ _ 0 0 0 one_pos h₁ h₁m h₂ h₂m hP).symm.trans (h 0).1),
    fun H => (h 0).2.2.2.ne' ((H 1 _ _ 0 0 0 one_pos h₁ h₁m h₂ h₂m hP).symm.trans (h 0).2.1)⟩

/-- **[BDeSDeSS09, Remark 3], p. 15, as printed, is false**: "this difference [`H_{2p+2,k,ℓ}^{(3)} − H_{2p+2,k,ℓ}^{(4)}`]
is not purely imaginary" fails for `k = ℓ`; it holds exactly for `k ≠ ℓ` (`remark_3`). -/
theorem remark_3_printed :
    ¬ ∀ k ℓ p : ℕ, ¬ ∀ ξ, IsPurelyImaginary n (ghcPoly₃ n k ℓ p ξ - ghcPoly₄ n k ℓ p ξ) :=
  fun h => h 0 0 0 ((isPurelyImaginary_ghcPoly_sub_iff 0 0 0).2 rfl)

end CliffordAnalysis.BDeSDeSS09
