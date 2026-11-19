/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteMonogenicDecomposition
public import CliffordAnalysis.Spherical.DiracSpherical

/-!
# [BDeSS06b]: Clifford–Hermite-monogenic operators

F. Brackx, N. De Schepper and F. Sommen, "Clifford–Hermite-monogenic operators," *Czechoslovak
Mathematical Journal* 56 (2006), no. 4, 1301–1322, doi:10.1007/s10587-006-0095-4
(Zbl 1164.47336); read in the authors' LaTeX source and its PDF (28 pp., a typescript at 1.5 line
spacing), whose PDF pages the docstrings give.  §1, pp. 2–6: introduction, (1), (2), the space `𝓜`.
§2, pp. 6–8: Clifford analysis, Clifford differential operators with polynomial coefficients.
§3, pp. 8–12: the space `𝓜`, (3), (4), the creation and annihilation operators, Proposition 1,
(5), Proposition 2.  §4, pp. 12–20: the Definition and Remarks 1–4 (p. 13), Proposition 3 (p. 14),
Proposition 4 with (6), (7) and the cases A.1–A.4 (pp. 15–18), Proposition 5 (p. 18), the Theorem
(pp. 19–20).  §5, pp. 20–27: 5.1 the operators `eⱼ`, Lemma 1 (pp. 20–23); 5.2 `x` and `∂`,
Lemmas 2–3 (pp. 23–25); 5.3 `xⱼ` (pp. 26–27); 5.4 `∂ⱼ` (p. 27).  References pp. 27–28.

The companion paper, F. Brackx, N. De Schepper and F. Sommen, "Clifford–Hermite-monogenic
operators in the polynomial framework," Proceedings of ICAM Hanoi 2004 (SAS International
Publications, Delhi, 2004), 239–246 (Zbl 1108.30036), is a distinct paper: it treats the
operators `∂² + E` and `Γ` on the polynomial spaces `H_{s,k}`; it is not stated here.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝᵐ` is `EuclideanSpace ℝ (Fin m)`, `ℂ_m` the coordinate
space `CliffordCoordVec m` of `ℂ ⊗ ℝ_{0,m}`; the operators `∂`, `x`, `eⱼ`, `xⱼ`, `∂ⱼ`, `E`, `Γ`,
`O₁ = ½(∂ − x)(∂ + x)`, `O₂ = ½(∂ + x)(∂ − x)` act on the `ℂ_m`-valued Schwartz functions as the
Dirac–Weyl system `schwartzDiracWeyl m` (`ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`,
`ClassicalAnalysis/DiracWeyl/DiracWeylLadder.lean`), with `½(∂² − x²) = halfOsc`, `τⱼ = tau j`,
`δⱼ = delta j`.  `φ_{s,P}(x) = exp(−|x|²/2) H_{s,m,k}(√2x) P(√2x)` is `cliffordHermiteFunction m s P`
for `P ∈ M⁺_ℓ(k)` (`homogeneousMonogenicSubmodule m k`), `C_{s,m,k}` is
`positionPowerDiracConstant m k s` (as an integer, `chConst m k s`); `𝓜_{s,k}` is
`cliffordHermiteSpanPiece m (s, k)`, `𝓜` is `cliffordHermiteSpan m`, and `𝓜_{j,t}` with integer
indices `cliffordHermiteSpanPieceZ m j t`.  An endomorphism of `𝓜` is a `ℂ`-linear map
`𝓜 → 𝓜`; an operator of `𝒟(ℂ_m)` restricted to `𝓜` is `diffRestrict`, and `O₁`, `O₂`, `eⱼ`, `x`,
`∂`, `xⱼ`, `∂ⱼ`, `τⱼ`, `δⱼ`, `m − 2 − 2Γ` on `𝓜` are `opOneM`, `opTwoM`, `cliffordGenM`, `posM`,
`diracM`, `coordM`, `derivM`, `tauM`, `deltaM`, `gammaShiftM`.  `χ^±_{λ,κ}` are `chMonogenic`,
`chAntiMonogenic`.

Where the formal statement departs from the paper:

* **`𝓜`** is the span of the `φ_{s,P}` in `𝓢(ℝᵐ; ℂ_m)`, the operators acting there; the statements
  about `L²(ℝᵐ)` (the orthogonal basis, `𝓜̄ = L²`, the orthogonality relation) are those of
  [BDeSS05b], the Hilbert sum `L²(ℝᵐ; ℂ_m) = ⨁̂ 𝒱_{s,k}`, with `∫_{S^{m−1}} P̄ Q dσ` for the
  orthonormal bases `P_k^{(j)}`, which are not chosen;
* **a Clifford endomorphism** of `𝓜` is read as a `ℂ`-linear endomorphism: the statements hold for
  all of them, the right `ℂ_m`-linearity being used nowhere; the degrees `λ`, `κ` are complex,
  integers in Proposition 4's cases and in the Theorem;
* **`𝓜_{j,t}` for `j < 0` or `t < 0` is `0`** (`cliffordHermiteSpanPieceZ`): the targets
  `𝓜_{s+λ,…}`, `𝓜_{s+m+2k+κ−1,…}` of the cases A.1–A.4, which the paper does not check for `j ≥ 0`,
  and the targets `𝓜_{s−2,k+1}`, `𝓜_{s−1,k}` of §5.3 at `s = 0`, `1`, `0`; "`t` must be positive"
  is read `t ≥ 0`;
* Proposition 4's "`s'`, `k'` depending on `s, k, λ, κ, m`" is the order of quantifiers
  `∃ s' k', ∀ A f`; the case B is stated through Proposition 4's general form
  (`proposition_4_proof`), not displayed in the paper;
* the Theorem's `A = ∑_{λ,κ}(A⁺_{λ,κ} + A⁻_{λ,κ})` is a locally finite sum (`∑ᶠ`, finitely many
  nonzero terms on each `f`), indexed by `ℤ × ℤ`; the blocks `A^{s',k'}_{s,k}` being both
  CH-monogenic and CH-anti-monogenic, the collected family may take `A⁻ = 0`;
* (3), (4) and the scaled recurrence and Dirac formula of §3 are read through
  `Q ↦ e^{−|x|²/2} Q(√2x)` (`gaussPoly`), `(∂ − 2x)` and `∂` on `Q(√2x)` being `√2((∂ − x)Q)(√2x)`
  and `√2(∂Q)(√2x)`;
* the proof of Proposition 2 uses `[r, Γ] = 0` only through `[r², Γ] = 0`, stated; `E = r∂_r` and
  `Γ = −x ∧ ∂` (§2) are the definitions of `euler` and `gamma`; the basis
  `{H_{s,m,k}(√2x)P_k^{(j)}(√2x)}` of the Clifford polynomials is stated unscaled, as the internal
  direct sum of the `H_{s,m,k} M⁺_ℓ(k)` (the `P_k^{(j)}` a basis of `M⁺_ℓ(k)` over `ℂ_m`);
* (1) and (2), recalled from [SVA92], are stated for real endomorphisms of the real Clifford
  polynomials; [SVA92]'s monogenic operators `A^±_{λ,κ}` are not defined in the paper, and (2) is
  read with `[E, A] = λA`, `[Γ, A] = κA` for the `+` family and the `−` family taken `0`;
* `dim M⁺_ℓ(k)` is the real dimension `2ᵐ C(m + k − 2, k)`; `m ≥ 1` replaces `m > 1` where it
  suffices, `m > 2` is kept in §5.1, 5.3, 5.4 and `m = 2` is stated as such;
* `(m − 2 − 2Γ)⁻¹` is `Ring.inverse` in `End(𝓜)`; `D⁰ = −X⁰` and `D¹ = X¹`, so the `∂ⱼ` tables of
  §5.4 ("completely similar") are those of §5.3 for parts of the same degrees.

Each declaration's docstring gives the page. This file is [BDeSS06b]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS06b

variable {m : ℕ}

/-! ### §1: introduction -/

/-- **[BDeSS06b, §1], p. 2**: the homogeneous Clifford polynomials of degree `k` are eigenspaces of
the Euler operator, `E R_k = k R_k`. -/
theorem section_1_euler {k : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m k) : polynomialEuler f = k • f :=
  polynomialEuler_eq_nsmul_of_mem_homogeneous hf

/-- **[BDeSS06b, (1)], p. 3**: every Clifford polynomial operator is a sum `A = ∑_ℓ A_ℓ` of
homogeneous operators, `A_ℓ 𝒫_k ⊂ 𝒫_{k+ℓ}`, determined by `[E, A_ℓ] = ℓA_ℓ`. -/
theorem equation_1 (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Aℓ : ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ ℓ, polynomialEulerRealEnd m * Aℓ ℓ - Aℓ ℓ * polynomialEulerRealEnd m = ((ℓ : ℤ) : ℝ) • Aℓ ℓ) ∧
      (∀ ℓ k, ∀ v ∈ homogeneousCliffordRealSubmodule m k,
        Aℓ ℓ v ∈ ⨆ (j : ℕ) (_ : (j : ℤ) = k + ℓ), homogeneousCliffordRealSubmodule m j) ∧
      ∀ v, (Function.support fun ℓ => Aℓ ℓ v).Finite ∧ A v = ∑ᶠ ℓ, Aℓ ℓ v :=
  exists_homogeneous_decomposition A

/-- **[BDeSS06b, §1], p. 3**: `Γ P_k = −k P_k` for `P_k ∈ M⁺_ℓ(k)`. -/
theorem section_1_gamma {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) :
    polynomialAngular M = -(k : ℝ) • M :=
  polynomialAngular_of_homogeneous_monogenic hM hmono

/-- **[BDeSS06b, §1], p. 3**: the monogenic decomposition `R_k = ∑_{s=0}^k xˢ P_{k−s}`, the pieces
`xˢ M⁺_ℓ(k − s)` of `𝒫_k` independent and spanning, `m ≥ 1`. -/
theorem section_1_monogenic_decomposition (hm : 0 < m) (k : ℕ) :
    iSupIndep (positionMonogenicPiece m k) ∧
      ⨆ s, positionMonogenicPiece m k s = (homogeneousCliffordSubmodule m k).restrictScalars ℝ :=
  cliffordFischer_internal_directSum hm k

/-- **[BDeSS06b, §1], p. 4**: `𝒫 = ⨁ M_{s,k}`, `M_{s,k} = {xˢ P_k : P_k ∈ M⁺_ℓ(k)}` the
simultaneous eigenspaces of `E` and `Γ`, `m ≥ 1`. -/
theorem section_1_fischer (hm : 0 < m) :
    IsJointEigenDecomposition (polynomialEulerRealEnd m) polynomialAngularLinearMap (cliffordFischerPiece m)
      (cliffordFischerEigen m) :=
  isJointEigenDecomposition_fischer hm

/-- **[BDeSS06b, (2)], p. 4**: the monogenic decomposition `A = ∑_{λ,κ} A_{λ,κ}` of a Clifford
polynomial operator, each `A_{λ,κ}` transforming every `M_{s,k}` into one `M_{s',k'}`, `m ≥ 1`. -/
theorem equation_2 (hm : 0 < m) (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Ap : ℤ × ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ p : ℤ × ℤ, IsLadder (polynomialEulerRealEnd m) polynomialAngularLinearMap (Ap p)
        ((p.1 : ℤ) : ℝ) ((p.2 : ℤ) : ℝ)) ∧
      (∀ p i, ∀ v ∈ cliffordFischerPiece m i, Ap p v ∈ ⨆ (j) (_ : (((cliffordFischerEigen m j).1 : ℤ) : ℝ) =
        ((cliffordFischerEigen m i).1 : ℤ) + ((p.1 : ℤ) : ℝ) ∧
          (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((cliffordFischerEigen m i).2 : ℤ) + ((p.2 : ℤ) : ℝ)),
            cliffordFischerPiece m j) ∧
      ∀ v, (Function.support fun p => Ap p v).Finite ∧ A v = ∑ᶠ p, Ap p v :=
  exists_monogenic_decomposition hm A

/-- **[BDeSS06b, §1], p. 4** (and §3, p. 9): `𝓜 = ∑_{s,k} 𝓜_{s,k}`. -/
theorem section_1_space : cliffordHermiteSpan m = ⨆ i, cliffordHermiteSpanPiece m i :=
  cliffordHermiteSpan_eq_iSup

/-! ### §2: Clifford analysis -/

/-- **[BDeSS06b, §2], p. 7**: `x² = −|x|²`. -/
theorem section_2_square (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSS06b, §2], p. 7**: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_2_laplace :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian :=
  (schwartzDiracWeyl m).dirac_mul_dirac

/-- **[BDeSS06b, §2], p. 8**: `dim M⁺_ℓ(k) = (m + k − 2)!/((m − 2)! k!)`, as the real dimension
`2ᵐ C(m + k − 2, k)`. -/
theorem section_2_dim (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k :=
  finrank_homogeneousMonogenic_closedForm hm k

/-! ### §3: the space `𝓜` and the operators `O₁`, `O₂` -/

/-- **[BDeSS06b, §3], pp. 8–9**: the `φ_{s,k,j}` constitute an orthogonal basis of `L²(ℝᵐ)`:
`L²(ℝᵐ; ℂ_m)` is the Hilbert sum of the `𝒱_{s,k} = span_ℂ {φ_{s,P} : P ∈ M⁺_ℓ(k)}`, `m ≥ 1`. -/
theorem section_3_basis (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i) fun i => (cliffordHermitePiece m i).subtypeₗᵢ :=
  cliffordHermitePiece_isHilbertSum hm

/-- **[BDeSS06b, §3], p. 9**: `H_{2s,m,k}` contains only even powers of `x`, `H_{2s+1,m,k}` only odd
ones. -/
theorem section_3_hermite_parity {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧
      cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P :=
  cliffordHermite_eq_hermiteSum hP hPm p

/-- **[BDeSS06b, §3], p. 9**: the orthogonality relation
`∫ φ̄_{s,k₁,j₁} φ_{t,k₂,j₂} dV = (γ_{s,k₁}/2^{m/2}) δ_{s,t} δ_{k₁,k₂} δ_{j₁,j₂}`. -/
theorem section_3_orthogonality (hm : 0 < m) {k l : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m l) (hQm : PolynomialMonogenic Q) (s t : ℕ) :
    cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite s P) x) *
        gaussPolyReal m (cliffordHermite t Q) x) =
      if s = t ∧ k = l then
        ((2 : ℝ) ^ (-(m : ℝ) / 2) * cliffordHermiteGamma m s k) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 :=
  cliffordIntegral_cliffordConj_mul_cliffordHermite_eq hm hP hPm hQ hQm s t

/-- **[BDeSS06b, §3], p. 9**: `𝓜 = ∑_{s,k} ⊕ 𝓜_{s,k}`, the sum direct, `m ≥ 1`. -/
theorem section_3_direct_sum (hm : 0 < m) : DirectSum.IsInternal (pieceM m) :=
  (isJointEigenDecomposition hm).isInternal

/-- **[BDeSS06b, §3], pp. 9–10**: the `H_{s,m,k}(x) P_k^{(j)}(x)` constitute a basis for the space
of Clifford polynomials: the Clifford polynomials are the internal direct sum of the
`H_{s,m,k} M⁺_ℓ(k)`, `(s, k) ∈ ℕ²`, `m ≥ 1`. -/
theorem section_3_polynomial_basis (hm : 0 < m) :
    DirectSum.IsInternal (cliffordHermitePolyPiece m) :=
  isInternal_cliffordHermitePolyPiece hm

/-- **[BDeSS06b, §3], p. 10**: every Clifford differential operator with polynomial coefficients
transforms an element of `𝓜` into an element of `𝓜`, `m ≥ 1`. -/
theorem section_3_invariance (hm : 0 < m) : cliffordDiffOps m ≤ spanStab m :=
  cliffordDiffOps_le_spanStab hm

/-- **[BDeSS06b, (3)], p. 10**: `(∂ − x)(e^{−|x|²/2} Q(√2x)) = e^{−|x|²/2}(∂ − 2x)(Q(√2x))
= −√2 e^{−|x|²/2} ((x − ∂)Q)(√2x)`. -/
theorem equation_3 (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (gaussPoly m Q) =
      -((√2 : ℂ) • gaussPoly m (cliffordHermiteStep m Q)) :=
  dirac_sub_pos_gaussPoly Q

/-- **[BDeSS06b, §3], p. 10**: the recurrence relation `(x − ∂)(H_{s,m,k} P_k) = H_{s+1,m,k} P_k`. -/
theorem section_3_recurrence (s : ℕ) (f : CliffordPolynomial m) :
    cliffordHermite (s + 1) f =
      polynomialPosition (cliffordHermite s f) - polynomialDirac (cliffordHermite s f) :=
  cliffordHermite_succ s f

/-- **[BDeSS06b, §3], p. 10**: the creation operator,
`(∂ − x)(φ_{s,k,j}) = −√2 φ_{s+1,k,j}`. -/
theorem section_3_creation (s : ℕ) (P : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -((√2 : ℂ) • cliffordHermiteFunction m (s + 1) P) :=
  dirac_sub_pos_cliffordHermiteFunction s P

/-- **[BDeSS06b, (4)], p. 10**: `(∂ + x)(e^{−|x|²/2} Q(√2x)) = e^{−|x|²/2} ∂(Q(√2x))
= √2 e^{−|x|²/2} (∂Q)(√2x)`. -/
theorem equation_4 (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (gaussPoly m Q) =
      (√2 : ℂ) • gaussPoly m (polynomialDirac Q) :=
  dirac_add_pos_gaussPoly Q

/-- **[BDeSS06b, §3], p. 11**: `∂(H_{s,m,k} P_k) = −C_{s,m,k} H_{s−1,m,k} P_k`. -/
theorem section_3_dirac {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 1) M) =
      -(positionPowerDiracConstant m k (s + 1) • cliffordHermite s M) :=
  polynomialDirac_cliffordHermite_succ hM hmono s

/-- **[BDeSS06b, §3], p. 11**: the annihilation operator,
`(∂ + x)(φ_{s,k,j}) = −√2 C_{s,m,k} φ_{s−1,k,j}`. -/
theorem section_3_annihilation {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -(((√2 * positionPowerDiracConstant m k s : ℝ) : ℂ) • cliffordHermiteFunction m (s - 1) P) :=
  dirac_add_pos_cliffordHermiteFunction hP hPm s

/-- **[BDeSS06b, Proposition 1], p. 11**: `O₁(φ_{s,k,j}) = C_{s,m,k} φ_{s,k,j}`. -/
theorem proposition_1_one {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).opOne (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m s P :=
  opOne_cliffordHermiteFunction hP hPm s

/-- **[BDeSS06b, Proposition 1], p. 11**: `O₂(φ_{s,k,j}) = C_{s+1,m,k} φ_{s,k,j}`. -/
theorem proposition_1_two {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).opTwo (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k (s + 1) : ℂ) • cliffordHermiteFunction m s P :=
  opTwo_cliffordHermiteFunction hP hPm s

/-- **[BDeSS06b, §3], p. 11**: the `𝓜_{s,k}` are simultaneous eigenspaces of `O₁` and `O₂`, with the
distinct eigenvalues `(C_{s,m,k}, C_{s+1,m,k})`, `m ≥ 1`. -/
theorem section_3_eigenspaces (hm : 0 < m) :
    IsJointEigenDecomposition (opOneM m) (opTwoM m) (pieceM m) (chEigen m) :=
  isJointEigenDecomposition hm

/-- **[BDeSS06b, §3], p. 12**: `Γ = −½(x∂ − ∂x − m)`. -/
theorem section_3_gamma :
    (schwartzDiracWeyl m).gamma = -((1 / 2 : ℂ) • ((schwartzDiracWeyl m).pos *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos - (m : _))) :=
  (schwartzDiracWeyl m).gamma_eq

/-- **[BDeSS06b, (5)], p. 12**: `O₁ = ½(∂² − x²) + (Γ − m/2)`. -/
theorem equation_5_one :
    (schwartzDiracWeyl m).opOne = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) +
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) :=
  (schwartzDiracWeyl m).opOne_eq

/-- **[BDeSS06b, (5)], p. 12**: `O₂ = ½(∂² − x²) − (Γ − m/2)`. -/
theorem equation_5_two :
    (schwartzDiracWeyl m).opTwo = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) -
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) :=
  (schwartzDiracWeyl m).opTwo_eq

/-- **[BDeSS06b, Proposition 2], p. 12**: `[O₁, O₂] = 0`. -/
theorem proposition_2 :
    (schwartzDiracWeyl m).opOne * (schwartzDiracWeyl m).opTwo =
      (schwartzDiracWeyl m).opTwo * (schwartzDiracWeyl m).opOne :=
  (schwartzDiracWeyl m).opOne_commute_opTwo

/-- **[BDeSS06b, Proposition 2, proof], p. 12**: `[Δ_m, Γ] = 0`. -/
theorem proposition_2_proof_laplacian :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).laplacian =
      (schwartzDiracWeyl m).laplacian * (schwartzDiracWeyl m).gamma :=
  (schwartzDiracWeyl m).gamma_commute_laplacian

/-- **[BDeSS06b, Proposition 2, proof], p. 12**: `[r, Γ] = 0`, read as `[r², Γ] = 0`. -/
theorem proposition_2_proof_normSq :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).normSq =
      (schwartzDiracWeyl m).normSq * (schwartzDiracWeyl m).gamma :=
  (schwartzDiracWeyl m).gamma_commute_normSq

/-- **[BDeSS06b, Proposition 2, proof], p. 12**: `[½(∂² − x²), Γ] = [½(−Δ_m + r²), Γ] = 0`. -/
theorem proposition_2_proof_halfOsc :
    (schwartzDiracWeyl m).halfOsc = (1 / 2 : ℂ) •
        (-(schwartzDiracWeyl m).laplacian + (schwartzDiracWeyl m).normSq) ∧
      Commute (schwartzDiracWeyl m).gamma (schwartzDiracWeyl m).halfOsc :=
  ⟨(schwartzDiracWeyl m).halfOsc_eq, (schwartzDiracWeyl m).gamma_commute_halfOsc⟩

/-! ### §4: Clifford–Hermite-monogenic operators -/

/-- **[BDeSS06b, Definition (i)], p. 13**: `A ∈ χ⁺_{λ,κ}` iff `[O₁, A] = λA` and `[O₂, A] = κA`. -/
theorem definition_i {A : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    A ∈ chMonogenic m a b ↔
      opOneM m * A - A * opOneM m = a • A ∧ opTwoM m * A - A * opTwoM m = b • A :=
  mem_chMonogenic_iff

/-- **[BDeSS06b, Definition (ii)], p. 13**: `B ∈ χ⁻_{λ,κ}` iff `O₁B = BO₂ + λB` and
`O₂B = BO₁ + κB`. -/
theorem definition_ii {B : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    B ∈ chAntiMonogenic m a b ↔
      opOneM m * B = B * opTwoM m + a • B ∧ opTwoM m * B = B * opOneM m + b • B :=
  mem_chAntiMonogenic_iff

/-- **[BDeSS06b, Remark 1], p. 13**: Clifford differential operators with polynomial coefficients
are endomorphisms of `𝓜`, `m ≥ 1`. -/
theorem remark_1 (hm : 0 < m) : cliffordDiffOps m ≤ spanStab m :=
  cliffordDiffOps_le_spanStab hm

/-- **[BDeSS06b, Remark 2], p. 13**: `O₁` and `O₂` are CH-monogenic of degree `(0, 0)`. -/
theorem remark_2 : opOneM m ∈ chMonogenic m 0 0 ∧ opTwoM m ∈ chMonogenic m 0 0 :=
  opOneM_mem_chMonogenic

/-- **[BDeSS06b, Remark 3], p. 13**: `A ∈ χ⁺_{λ,κ}` iff `[½(−Δ_m + r²), A] = ½(λ + κ)A` and
`[Γ − m/2, A] = ½(λ − κ)A`. -/
theorem remark_3 {A : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    A ∈ chMonogenic m a b ↔
      halfOscM m * A - A * halfOscM m = ((a + b) / 2) • A ∧
        (gammaM m - ((m : ℂ) / 2) • 1) * A - A * (gammaM m - ((m : ℂ) / 2) • 1) =
          ((a - b) / 2) • A :=
  mem_chMonogenic_iff_half

/-- **[BDeSS06b, Remark 4], p. 13**: `B ∈ χ⁻_{λ,κ}` iff
`½(−Δ_m + r²)B = B ½(−Δ_m + r²) + ½(λ + κ)B` and `(Γ − m/2)B = −B(Γ − m/2) + ½(λ − κ)B`. -/
theorem remark_4 {B : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    B ∈ chAntiMonogenic m a b ↔
      halfOscM m * B = B * halfOscM m + ((a + b) / 2) • B ∧
        (gammaM m - ((m : ℂ) / 2) • 1) * B = -(B * (gammaM m - ((m : ℂ) / 2) • 1)) +
          ((a - b) / 2) • B :=
  mem_chAntiMonogenic_iff_half

/-- **[BDeSS06b, Proposition 3 (i)], p. 14**: `A ∈ χ⁺_{λ,κ}`, `B ∈ χ⁺_{λ',κ'}` give
`AB, BA ∈ χ⁺_{λ+λ',κ+κ'}`. -/
theorem proposition_3_i {A B : Module.End ℂ (cliffordHermiteSpan m)} {a b c d : ℂ}
    (hA : A ∈ chMonogenic m a b) (hB : B ∈ chMonogenic m c d) :
    A * B ∈ chMonogenic m (a + c) (b + d) ∧ B * A ∈ chMonogenic m (a + c) (b + d) :=
  chMonogenic_mul hA hB

/-- **[BDeSS06b, Proposition 3 (ii)], p. 14**: `A ∈ χ⁻_{λ,κ}`, `B ∈ χ⁻_{λ',κ'}` give
`AB ∈ χ⁺_{λ+κ',λ'+κ}` and `BA ∈ χ⁺_{λ'+κ,λ+κ'}`. -/
theorem proposition_3_ii {A B : Module.End ℂ (cliffordHermiteSpan m)} {a b c d : ℂ}
    (hA : A ∈ chAntiMonogenic m a b) (hB : B ∈ chAntiMonogenic m c d) :
    A * B ∈ chMonogenic m (a + d) (c + b) ∧ B * A ∈ chMonogenic m (c + b) (a + d) :=
  chAntiMonogenic_mul hA hB

/-- **[BDeSS06b, Proposition 3 (iii)], p. 14**: `A ∈ χ⁺_{λ,κ}`, `B ∈ χ⁻_{λ',κ'}` give
`AB ∈ χ⁻_{λ+λ',κ+κ'}` and `BA ∈ χ⁻_{λ'+κ,λ+κ'}`. -/
theorem proposition_3_iii {A B : Module.End ℂ (cliffordHermiteSpan m)} {a b c d : ℂ}
    (hA : A ∈ chMonogenic m a b) (hB : B ∈ chAntiMonogenic m c d) :
    A * B ∈ chAntiMonogenic m (a + c) (b + d) ∧ B * A ∈ chAntiMonogenic m (c + b) (a + d) :=
  chMonogenic_mul_chAntiMonogenic hA hB

/-- **[BDeSS06b, Proposition 4], p. 15**: for `A ∈ χ⁺_{λ,κ}` and `f ∈ 𝓜_{s,k}`, `Af ∈ 𝓜_{s',k'}`
for some `s'`, `k'` depending on `s`, `k`, `λ`, `κ` and `m`, `m ≥ 1`. -/
theorem proposition_4 (hm : 0 < m) (s k : ℕ) (a b : ℂ) :
    ∃ s' k' : ℕ, ∀ A ∈ chMonogenic m a b, ∀ f : cliffordHermiteSpan m,
      (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k) →
        (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s', k') :=
  exists_chMonogenic_mapsTo hm s k a b

/-- **[BDeSS06b, Proposition 4, proof], p. 15**: `O₁(Af) = (C_{s,m,k} + λ)Af`,
`O₂(Af) = (C_{s+1,m,k} + κ)Af`, so the coefficients `a_{j,t,i}` vanish unless
`C_{j,m,t} = C_{s,m,k} + λ` and `C_{j+1,m,t} = C_{s+1,m,k} + κ`; this is case B as well. -/
theorem proposition_4_proof (hm : 0 < m) {a b : ℂ} {A : Module.End ℂ (cliffordHermiteSpan m)}
    (hA : A ∈ chMonogenic m a b) {i : ℕ × ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m i) :
    (A f : CliffordSchwartz m) ∈ ⨆ (j) (_ : (((chEigen m j).1 : ℤ) : ℂ) = ((chEigen m i).1 : ℤ) + a ∧
      (((chEigen m j).2 : ℤ) : ℂ) = ((chEigen m i).2 : ℤ) + b), cliffordHermiteSpanPiece m j :=
  chMonogenic_mem_iSup hm hA hf

/-- **[BDeSS06b, (6)], p. 16**: at most one pair `(j, t)` satisfies `C_{j,m,t} = C_{s,m,k} + λ`,
`C_{j+1,m,t} = C_{s+1,m,k} + κ`, `m ≥ 1`. -/
theorem equation_6 (hm : 0 < m) (s k : ℕ) (a b : ℤ) (j j' : ℕ × ℕ)
    (hj : chConst m j.2 j.1 = chConst m k s + a ∧ chConst m j.2 (j.1 + 1) = chConst m k (s + 1) + b)
    (hj' : chConst m j'.2 j'.1 = chConst m k s + a ∧
      chConst m j'.2 (j'.1 + 1) = chConst m k (s + 1) + b) : j = j' :=
  chEigen_system_unique hm s k a b j j' hj hj'

/-- **[BDeSS06b, (7)], p. 16**: for even `s`, (6) reads `C_{j,m,t} = s + λ`,
`C_{j+1,m,t} = s + m + 2k + κ`. -/
theorem equation_7 {s : ℕ} (hs : Even s) (k : ℕ) :
    chConst m k s = s ∧ chConst m k (s + 1) = s + m + 2 * k :=
  chConst_even hs k

/-- **[BDeSS06b, Proposition 4, case A.1], p. 16**: `m` odd, `λ` odd, `s` even: `κ` must be odd,
`A𝓜_{s,k} = 0` for `2k > λ + 2 − 2m − κ`, `A𝓜_{s,k} ⊂ 𝓜_{s+m+2k+κ−1,(λ+2−2m−2k−κ)/2}` for
`2k ≤ λ + 2 − 2m − κ`. -/
theorem proposition_4_case_A_1 (hm : 0 < m) (hmo : Odd m) {a b : ℤ} (ha : Odd a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even b → (A f : CliffordSchwartz m) = 0) ∧
    (Odd b → a + 2 - 2 * m - b < 2 * k → (A f : CliffordSchwartz m) = 0) ∧
    (Odd b → 2 * k ≤ a + 2 - 2 * m - b → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + m + 2 * k + b - 1) ((a + 2 - 2 * m - 2 * k - b) / 2)) :=
  chMonogenic_caseA1 hm hmo ha hA hs hf

/-- **[BDeSS06b, Proposition 4, case A.2], pp. 16–17**: `m` odd, `λ` even, `s` even: `κ` must be
even, `A𝓜_{s,k} = 0` for `2k < λ − κ`, `A𝓜_{s,k} ⊂ 𝓜_{s+λ,(2k+κ−λ)/2}` for `2k ≥ λ − κ`. -/
theorem proposition_4_case_A_2 (hm : 0 < m) (hmo : Odd m) {a b : ℤ} (ha : Even a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Odd b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → 2 * k < a - b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → a - b ≤ 2 * k → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + a) ((2 * k + b - a) / 2)) :=
  chMonogenic_caseA2 hm hmo ha hA hs hf

/-- **[BDeSS06b, Proposition 4, case A.3], p. 17**: `m` even, `λ` odd, `s` even: `A𝓜_{s,k} = 0`. -/
theorem proposition_4_case_A_3 (hm : 0 < m) (hme : Even m) {a b : ℤ} (ha : Odd a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (A f : CliffordSchwartz m) = 0 :=
  chMonogenic_caseA3 hm hme ha hA hs hf

/-- **[BDeSS06b, Proposition 4, case A.4], pp. 17–18**: `m` even, `λ` even, `s` even:
`A𝓜_{s,k} = 0` for odd `κ`; for even `κ`, `A𝓜_{s,k} ⊂ 𝓜_{s+λ,(2k+κ−λ)/2}` for `2k ≥ λ − κ`, `0`
for `λ − κ − (2m − 2) < 2k < λ − κ`, `⊂ 𝓜_{s+m+2k+κ−1,(λ−2m+2−2k−κ)/2}` for
`2k ≤ λ − κ − (2m − 2)`. -/
theorem proposition_4_case_A_4 (hm : 0 < m) (hme : Even m) {a b : ℤ} (ha : Even a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Odd b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → a - b ≤ 2 * k → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + a) ((2 * k + b - a) / 2)) ∧
    (Even b → a - b - (2 * m - 2) < 2 * k → 2 * k < a - b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → 2 * k ≤ a - b - (2 * m - 2) → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + m + 2 * k + b - 1) ((a - 2 * m + 2 - 2 * k - b) / 2)) :=
  chMonogenic_caseA4 hm hme ha hA hs hf

/-- **[BDeSS06b, Proposition 5], p. 18**: for `B ∈ χ⁻_{λ,κ}` and `f ∈ 𝓜_{s,k}`, `Bf ∈ 𝓜_{s',k'}`
for some `s'`, `k'` depending on `s`, `k`, `λ`, `κ` and `m`, `m ≥ 1`. -/
theorem proposition_5 (hm : 0 < m) (s k : ℕ) (a b : ℂ) :
    ∃ s' k' : ℕ, ∀ B ∈ chAntiMonogenic m a b, ∀ f : cliffordHermiteSpan m,
      (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k) →
        (B f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s', k') :=
  exists_chAntiMonogenic_mapsTo hm s k a b

/-- **[BDeSS06b, Theorem], p. 19**: every Clifford endomorphism of `𝓜` admits a
CHM-decomposition `A = ∑_{λ,κ}(A⁺_{λ,κ} + A⁻_{λ,κ})`, `A^±_{λ,κ} ∈ χ^±_{λ,κ}`, `m ≥ 1`. -/
theorem theorem_chm_decomposition (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m)) :
    ∃ Ap Am : ℤ × ℤ → Module.End ℂ (cliffordHermiteSpan m),
      (∀ p : ℤ × ℤ, Ap p ∈ chMonogenic m p.1 p.2 ∧ Am p ∈ chAntiMonogenic m p.1 p.2) ∧
      ∀ f, (Function.support fun p => Ap p f + Am p f).Finite ∧ A f = ∑ᶠ p, (Ap p f + Am p f) :=
  exists_chm_decomposition hm A

/-- **[BDeSS06b, Theorem, proof], p. 19**: the projection onto `𝓜_{s,k}`. -/
theorem theorem_proof_projection (hm : 0 < m) (i : ℕ × ℕ) :
    (∀ f : cliffordHermiteSpan m, (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m i →
      chProj hm i f = f) ∧
    (∀ j ≠ i, ∀ f : cliffordHermiteSpan m, (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m j →
      chProj hm i f = 0) ∧
    ∀ f, ((chProj hm i f : cliffordHermiteSpan m) : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m i :=
  chProj_spec hm i

/-- **[BDeSS06b, Theorem, proof], p. 19**: `A = ∑_{s,k} A_{s,k}`, `A_{s,k}|_{𝓜_{s,k}} = A|_{𝓜_{s,k}}`,
`A_{s,k}|_{𝓜_{s',k'}} = 0`, `A_{s,k} = ∑_{s',k'} A^{s',k'}_{s,k}`,
`A^{s',k'}_{s,k} : 𝓜_{s,k} → 𝓜_{s',k'}`, `A^{s',k'}_{s,k}|_{𝓜_{s'',k''}} = 0`, so
`A = ∑_{s,k} ∑_{s',k'} A^{s',k'}_{s,k}`. -/
theorem theorem_proof_blocks (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m))
    (f : cliffordHermiteSpan m) :
    ((Function.support fun i => A (chProj hm i f)).Finite ∧ A f = ∑ᶠ i, A (chProj hm i f)) ∧
    (∀ i, (Function.support fun i' => chBlock hm A i i' f).Finite ∧
      A (chProj hm i f) = ∑ᶠ i', chBlock hm A i i' f) ∧
    (∀ i j : ℕ × ℕ, (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m j →
      A (chProj hm i f) = if j = i then A f else 0) ∧
    (∀ i i', ((chBlock hm A i i' f : cliffordHermiteSpan m) : CliffordSchwartz m) ∈
      cliffordHermiteSpanPiece m i') ∧
    (∀ i i' j, j ≠ i → (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m j →
      chBlock hm A i i' f = 0) :=
  chBlock_decomposition hm A f

/-- **[BDeSS06b, Theorem, proof], p. 19**: every `A^{s',k'}_{s,k}` is both CH-monogenic and
CH-anti-monogenic. -/
theorem theorem_proof_both (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m)) (s k s' k' : ℕ) :
    chBlock hm A (s, k) (s', k') ∈
        chMonogenic m (chConst m k' s' - chConst m k s : ℤ)
          (chConst m k' (s' + 1) - chConst m k (s + 1) : ℤ) ∧
      chBlock hm A (s, k) (s', k') ∈
        chAntiMonogenic m (chConst m k' s' - chConst m k (s + 1) : ℤ)
          (chConst m k' (s' + 1) - chConst m k s : ℤ) :=
  chBlock_mem hm A s k s' k'

/-- **[BDeSS06b, Theorem, proof], p. 19**: for even `s`, `s'`,
`A^{s',k'}_{s,k} ∈ χ⁺_{s'−s,s'−s+2(k'−k)}` and `A^{s',k'}_{s,k} ∈ χ⁻_{s'−s−m−2k,s'−s+m+2k'}`. -/
theorem theorem_proof_even (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m)) {s s' : ℕ}
    (hs : Even s) (hs' : Even s') (k k' : ℕ) :
    chBlock hm A (s, k) (s', k') ∈ chMonogenic m ((s' : ℤ) - s) ((s' : ℤ) - s + 2 * (k' - k)) ∧
      chBlock hm A (s, k) (s', k') ∈
        chAntiMonogenic m ((s' : ℤ) - s - m - 2 * k) ((s' : ℤ) - s + m + 2 * k') :=
  chBlock_mem_even hm A hs hs' k k'

/-! ### §5.1: the operators `f ↦ eⱼ f` -/

/-- **[BDeSS06b, §5.1], p. 20**: `[½(∂² − x²), eⱼ] = 0`. -/
theorem section_5_1_halfOsc (j : Fin m) :
    Commute ((schwartzDiracWeyl m).G j) (schwartzDiracWeyl m).halfOsc :=
  (schwartzDiracWeyl m).G_commute_halfOsc j

/-- **[BDeSS06b, §5.1], p. 20**: for `m = 2`, `Γ eⱼ = −eⱼ Γ`. -/
theorem section_5_1_two_gamma (j : Fin 2) :
    (schwartzDiracWeyl 2).gamma * (schwartzDiracWeyl 2).G j =
      -((schwartzDiracWeyl 2).G j * (schwartzDiracWeyl 2).gamma) :=
  (schwartzDiracWeyl 2).gamma_anticomm_G_two j

/-- **[BDeSS06b, §5.1], p. 20**: for `m = 2`, `O₁eⱼ = eⱼO₂ − meⱼ` and `O₂eⱼ = eⱼO₁ + meⱼ`. -/
theorem section_5_1_two_relations (j : Fin 2) :
    IsAntiLadder (schwartzDiracWeyl 2).opOne (schwartzDiracWeyl 2).opTwo ((schwartzDiracWeyl 2).G j)
      (-((2 : ℕ) : ℂ)) ((2 : ℕ) : ℂ) :=
  (schwartzDiracWeyl 2).isAntiLadder_G_of_anticomm j ((schwartzDiracWeyl 2).gamma_anticomm_G_two j)

/-- **[BDeSS06b, §5.1], p. 20**: for `m = 2`, `eⱼ ∈ χ⁻_{−2,2}`. -/
theorem section_5_1_two (j : Fin 2) : cliffordGenM two_pos j ∈ chAntiMonogenic 2 (-2) 2 :=
  cliffordGenM_mem_two j

/-- **[BDeSS06b, Lemma 1], p. 21**: `τⱼ ∈ χ⁺_{0,0}` and `δⱼ ∈ χ⁻_{−2,2}`. -/
theorem lemma_1 (hm : 0 < m) (j : Fin m) :
    tauM hm j ∈ chMonogenic m 0 0 ∧ deltaM hm j ∈ chAntiMonogenic m (-2) 2 :=
  ⟨tauM_mem hm j, deltaM_mem hm j⟩

/-- **[BDeSS06b, Lemma 1, proof], p. 21**: `[½(∂² − x²), τⱼ] = 0`. -/
theorem lemma_1_proof_halfOsc_tau (j : Fin m) :
    Commute (schwartzDiracWeyl m).halfOsc ((schwartzDiracWeyl m).tau j) :=
  (schwartzDiracWeyl m).halfOsc_commute_tau j

/-- **[BDeSS06b, Lemma 1, proof], p. 21**: the Laplace–Beltrami operator
`Δ*_ω = Γ(m − 2 − Γ) = r²Δ − E(E + m − 2)` is a scalar operator. -/
theorem lemma_1_proof_laplaceBeltrami (j : Fin m) :
    (schwartzDiracWeyl m).gamma * ((m : _) - 2 - (schwartzDiracWeyl m).gamma) =
        (schwartzDiracWeyl m).normSq * (schwartzDiracWeyl m).laplacian -
          (schwartzDiracWeyl m).euler * ((schwartzDiracWeyl m).euler + (m : _) - 2) ∧
      Commute ((schwartzDiracWeyl m).G j)
        ((schwartzDiracWeyl m).gamma * ((m : _) - 2 - (schwartzDiracWeyl m).gamma)) :=
  ⟨(schwartzDiracWeyl m).laplaceBeltrami, (schwartzDiracWeyl m).G_commute_laplaceBeltrami j⟩

/-- **[BDeSS06b, Lemma 1, proof], p. 21**: `[Γ, τⱼ] = [Δ*_ω, eⱼ]`. -/
theorem lemma_1_proof_gamma_tau (j : Fin m) :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).tau j -
        (schwartzDiracWeyl m).tau j * (schwartzDiracWeyl m).gamma =
      (schwartzDiracWeyl m).gamma * ((m : _) - 2 - (schwartzDiracWeyl m).gamma) *
          (schwartzDiracWeyl m).G j -
        (schwartzDiracWeyl m).G j * ((schwartzDiracWeyl m).gamma * ((m : _) - 2 -
          (schwartzDiracWeyl m).gamma)) :=
  (schwartzDiracWeyl m).gamma_mul_tau_sub j

/-- **[BDeSS06b, Lemma 1, proof], p. 21**: `O₁τⱼ = τⱼO₁` and `O₂τⱼ = τⱼO₂`. -/
theorem lemma_1_proof_tau (j : Fin m) :
    IsLadder (schwartzDiracWeyl m).opOne (schwartzDiracWeyl m).opTwo ((schwartzDiracWeyl m).tau j)
      (0 : ℂ) 0 :=
  (schwartzDiracWeyl m).isLadder_tau j

/-- **[BDeSS06b, Lemma 1, proof], p. 21**: `[½(∂² − x²), δⱼ] = 0`. -/
theorem lemma_1_proof_halfOsc_delta (j : Fin m) :
    Commute (schwartzDiracWeyl m).halfOsc ((schwartzDiracWeyl m).delta j) :=
  (schwartzDiracWeyl m).halfOsc_commute_delta j

/-- **[BDeSS06b, Lemma 1, proof], p. 21**: `Γδⱼ = (m − 2)δⱼ − δⱼΓ`. -/
theorem lemma_1_proof_gamma_delta (j : Fin m) :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).delta j =
      ((m : _) - 2) * (schwartzDiracWeyl m).delta j -
        (schwartzDiracWeyl m).delta j * (schwartzDiracWeyl m).gamma :=
  (schwartzDiracWeyl m).gamma_mul_delta j

/-- **[BDeSS06b, Lemma 1, proof], p. 22**: `O₁δⱼ = δⱼO₂ − 2δⱼ` and `O₂δⱼ = δⱼO₁ + 2δⱼ`. -/
theorem lemma_1_proof_delta (j : Fin m) :
    IsAntiLadder (schwartzDiracWeyl m).opOne (schwartzDiracWeyl m).opTwo
      ((schwartzDiracWeyl m).delta j) (-2 : ℂ) 2 :=
  (schwartzDiracWeyl m).isAntiLadder_delta j

/-- **[BDeSS06b, §5.1], p. 22**: `τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`. -/
theorem section_5_1_sum (hm : 0 < m) (j : Fin m) :
    tauM hm j + deltaM hm j = cliffordGenM hm j * gammaShiftM hm :=
  tauM_add_deltaM hm j

/-- **[BDeSS06b, §5.1], p. 22**: `m − 2 − 2Γ` has the eigenvalues `2k + m − 2` (`s` even) and
`−(m + 2k)` (`s` odd) on `𝓜_{s,k}`. -/
theorem section_5_1_eigenvalues (hm : 0 < m) (i : ℕ × ℕ) (f : cliffordHermiteSpan m)
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m i) :
    gammaShiftM hm f = chGammaShiftEigen m i • f :=
  gammaShiftM_piece hm i f hf

/-- **[BDeSS06b, §5.1], p. 22**: for `m > 2` these are never zero, and `m − 2 − 2Γ` is invertible
in the endomorphisms of `𝓜`. -/
theorem section_5_1_invertible (hm : 2 < m) : IsUnit (gammaShiftM (Nat.zero_lt_of_lt hm)) :=
  isUnit_gammaShiftM hm

/-- **[BDeSS06b, §5.1], p. 22**: `eⱼ = (τⱼ + δⱼ)(m − 2 − 2Γ)⁻¹ = E⁰ⱼ + E¹ⱼ`, `m > 2`. -/
theorem section_5_1_decomposition (hm : 2 < m) (j : Fin m) :
    cliffordGenM (Nat.zero_lt_of_lt hm) j =
        (tauM (Nat.zero_lt_of_lt hm) j + deltaM (Nat.zero_lt_of_lt hm) j) * gammaShiftInvM (Nat.zero_lt_of_lt hm) ∧
      cliffordGenM (Nat.zero_lt_of_lt hm) j = cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j :=
  cliffordGenM_eq hm j

/-- **[BDeSS06b, §5.1], p. 22**: `m − 2 − 2Γ ∈ χ⁺_{0,0}` and `(m − 2 − 2Γ)⁻¹ ∈ χ⁺_{0,0}`, `m > 2`. -/
theorem section_5_1_inverse (hm : 2 < m) :
    gammaShiftM (Nat.zero_lt_of_lt hm) ∈ chMonogenic m 0 0 ∧
      gammaShiftInvM (Nat.zero_lt_of_lt hm) ∈ chMonogenic m 0 0 :=
  ⟨gammaShiftM_mem _, gammaShiftInvM_mem hm⟩

/-- **[BDeSS06b, §5.1], p. 23**: `E⁰ⱼ ∈ χ⁺_{0,0}` and `E¹ⱼ ∈ χ⁻_{−2,2}`, `m > 2`. -/
theorem section_5_1_degrees (hm : 2 < m) (j : Fin m) :
    cliffordGenZeroM (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 0 ∧
      cliffordGenOneM (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 2 :=
  ⟨cliffordGenZeroM_mem hm j, cliffordGenOneM_mem hm j⟩

/-- **[BDeSS06b, §5.1], p. 23**: `E⁰ⱼ : 𝓜_{s,k} → 𝓜_{s,k}`, `m > 2`. -/
theorem section_5_1_action_zero (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k) :=
  cliffordGenZeroM_mapsTo hm j hf

/-- **[BDeSS06b, §5.1], p. 23**: `E¹ⱼ : 𝓜_{s,k} → 𝓜_{s+1,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even,
`k = 0`), `𝓜_{s−1,k+1}` (`s` odd), `m > 2`. -/
theorem section_5_1_action_one (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → 1 ≤ k → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 1) (k - 1)) ∧
    (Even s → k = 0 → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) ∧
    (Odd s → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 1) (k + 1)) :=
  cliffordGenOneM_mapsTo hm j hf

/-! ### §5.2: the operators `f ↦ x f` and `f ↦ ∂ f` -/

/-- **[BDeSS06b, §5.2], p. 23**: `Γx = x(m − 1 − Γ)`. -/
theorem section_5_2_gamma_pos :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).pos =
      (schwartzDiracWeyl m).pos * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) :=
  (schwartzDiracWeyl m).gamma_mul_pos

/-- **[BDeSS06b, §5.2], p. 23**: `Γ∂ = ∂(m − 1 − Γ)`. -/
theorem section_5_2_gamma_dirac :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).dirac =
      (schwartzDiracWeyl m).dirac * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) :=
  (schwartzDiracWeyl m).gamma_mul_dirac

/-- **[BDeSS06b, Lemma 2], p. 23**: `[½(∂² − x²), x] = −∂`. -/
theorem lemma_2_pos :
    (schwartzDiracWeyl m).halfOsc * (schwartzDiracWeyl m).pos -
      (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).halfOsc = -(schwartzDiracWeyl m).dirac :=
  (schwartzDiracWeyl m).halfOsc_comm_pos

/-- **[BDeSS06b, Lemma 2], p. 23**: `[½(∂² − x²), ∂] = −x`. -/
theorem lemma_2_dirac :
    (schwartzDiracWeyl m).halfOsc * (schwartzDiracWeyl m).dirac -
      (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).halfOsc = -(schwartzDiracWeyl m).pos :=
  (schwartzDiracWeyl m).halfOsc_comm_dirac

/-- **[BDeSS06b, Lemma 2, proof], p. 24**: `∂²x − x∂² = −2∂`. -/
theorem lemma_2_proof_pos :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos -
      (schwartzDiracWeyl m).pos * ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac) =
        -(2 * (schwartzDiracWeyl m).dirac) :=
  (schwartzDiracWeyl m).dirac_sq_mul_pos

/-- **[BDeSS06b, Lemma 2, proof], p. 24**: `x²∂ − ∂x² = 2x`. -/
theorem lemma_2_proof_dirac :
    (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac -
      (schwartzDiracWeyl m).dirac * ((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) =
        2 * (schwartzDiracWeyl m).pos :=
  (schwartzDiracWeyl m).pos_sq_mul_dirac

/-- **[BDeSS06b, §5.2], pp. 24–25**: `O₁x = xO₂ − x − ∂`. -/
theorem section_5_2_opOne_pos :
    (schwartzDiracWeyl m).opOne * (schwartzDiracWeyl m).pos =
      (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).opTwo - (schwartzDiracWeyl m).pos -
        (schwartzDiracWeyl m).dirac :=
  (schwartzDiracWeyl m).opOne_mul_pos

/-- **[BDeSS06b, §5.2], p. 25**: `O₂x = xO₁ + x − ∂`. -/
theorem section_5_2_opTwo_pos :
    (schwartzDiracWeyl m).opTwo * (schwartzDiracWeyl m).pos =
      (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).pos -
        (schwartzDiracWeyl m).dirac :=
  (schwartzDiracWeyl m).opTwo_mul_pos

/-- **[BDeSS06b, §5.2], p. 25**: `O₁∂ = ∂O₂ − ∂ − x`. -/
theorem section_5_2_opOne_dirac :
    (schwartzDiracWeyl m).opOne * (schwartzDiracWeyl m).dirac =
      (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).opTwo - (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos :=
  (schwartzDiracWeyl m).opOne_mul_dirac

/-- **[BDeSS06b, §5.2], p. 25**: `O₂∂ = ∂O₁ + ∂ − x`. -/
theorem section_5_2_opTwo_dirac :
    (schwartzDiracWeyl m).opTwo * (schwartzDiracWeyl m).dirac =
      (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos :=
  (schwartzDiracWeyl m).opTwo_mul_dirac

/-- **[BDeSS06b, §5.2], p. 25**: `x` is neither CH-monogenic nor CH-anti-monogenic, `m ≥ 1`. -/
theorem section_5_2_pos_neither (hm : 0 < m) (a b : ℂ) :
    posM hm ∉ chMonogenic m a b ∧ posM hm ∉ chAntiMonogenic m a b :=
  posM_not_mem hm a b

/-- **[BDeSS06b, §5.2], p. 25**: `∂` is neither CH-monogenic nor CH-anti-monogenic, `m ≥ 1`. -/
theorem section_5_2_dirac_neither (hm : 0 < m) (a b : ℂ) :
    diracM hm ∉ chMonogenic m a b ∧ diracM hm ∉ chAntiMonogenic m a b :=
  diracM_not_mem hm a b

/-- **[BDeSS06b, Lemma 3], p. 25**: `x + ∂ ∈ χ⁻_{−2,0}` and `x − ∂ ∈ χ⁻_{0,2}`. -/
theorem lemma_3 (hm : 0 < m) :
    posM hm + diracM hm ∈ chAntiMonogenic m (-2) 0 ∧ posM hm - diracM hm ∈ chAntiMonogenic m 0 2 :=
  ⟨posAddDiracM_mem hm, posSubDiracM_mem hm⟩

/-- **[BDeSS06b, §5.2], p. 25**: `x = X⁰ + X¹` and `∂ = D⁰ + D¹`, `X⁰ = ½(x − ∂) ∈ χ⁻_{0,2}`,
`X¹ = ½(x + ∂) ∈ χ⁻_{−2,0}`, `D⁰ = −½(x − ∂) ∈ χ⁻_{0,2}`, `D¹ = ½(x + ∂) ∈ χ⁻_{−2,0}`. -/
theorem section_5_2_decomposition (hm : 0 < m) :
    posM hm = posZeroM hm + posOneM hm ∧ diracM hm = -posZeroM hm + posOneM hm ∧
      posZeroM hm ∈ chAntiMonogenic m 0 2 ∧ posOneM hm ∈ chAntiMonogenic m (-2) 0 ∧
      -posZeroM hm ∈ chAntiMonogenic m 0 2 :=
  posM_diracM_decomposition hm

/-! ### §5.3: the operators `f ↦ xⱼ f` -/

/-- **[BDeSS06b, §5.3], p. 26**: `xⱼ = −½(x eⱼ + eⱼ x)`. -/
theorem section_5_3_coordinate (hm : 0 < m) (j : Fin m) :
    coordM hm j = -((1 / 2 : ℂ) • (posM hm * cliffordGenM hm j + cliffordGenM hm j * posM hm)) :=
  coordM_eq_half hm j

/-- **[BDeSS06b, §5.3], p. 26**: `xⱼ = −½((X⁰ + X¹)(E⁰ⱼ + E¹ⱼ) + (E⁰ⱼ + E¹ⱼ)(X⁰ + X¹))
= x⁰ⱼ + x¹ⱼ + x²ⱼ + x³ⱼ + x⁴ⱼ + x⁵ⱼ`, `m > 2`. -/
theorem section_5_3_decomposition (hm : 2 < m) (j : Fin m) :
    coordM (Nat.zero_lt_of_lt hm) j = -((1 / 2 : ℂ) •
        ((posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)) *
            (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) +
          (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) *
            (posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)))) ∧
      coordM (Nat.zero_lt_of_lt hm) j = coordPart0 (Nat.zero_lt_of_lt hm) j + coordPart1 (Nat.zero_lt_of_lt hm) j +
        coordPart2 (Nat.zero_lt_of_lt hm) j + coordPart3 (Nat.zero_lt_of_lt hm) j + coordPart4 (Nat.zero_lt_of_lt hm) j +
          coordPart5 (Nat.zero_lt_of_lt hm) j :=
  coordM_eq hm j

/-- **[BDeSS06b, §5.3], p. 26**: `x⁰ⱼ ∈ χ⁺_{2,0}`, `x¹ⱼ ∈ χ⁺_{0,2}`, `x²ⱼ ∈ χ⁺_{−2,0}`,
`x³ⱼ ∈ χ⁺_{0,−2}`, `x⁴ⱼ ∈ χ⁻_{0,2}`, `x⁵ⱼ ∈ χ⁻_{−2,0}`, `m > 2`. -/
theorem section_5_3_degrees (hm : 2 < m) (j : Fin m) :
    coordPart0 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 2 0 ∧
      coordPart1 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 2 ∧
      coordPart2 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m (-2) 0 ∧
      coordPart3 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 (-2) ∧
      coordPart4 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m 0 2 ∧
      coordPart5 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 0 :=
  ⟨coordPart0_mem hm j, coordPart1_mem hm j, coordPart2_mem hm j, coordPart3_mem hm j,
    coordPart4_mem hm j, coordPart5_mem hm j⟩

/-- **[BDeSS06b, §5.3], p. 26**: `x⁰ⱼ : 𝓜_{s,k} → 𝓜_{s+2,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even,
`k = 0`), `𝓜_{s,k+1}` (`s` odd), `m > 2`. -/
theorem section_5_3_action_0 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → 1 ≤ k → (coordPart0 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 2) (k - 1)) ∧
    (Even s → k = 0 → (coordPart0 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) ∧
    (Odd s → (coordPart0 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k + 1)) :=
  chMonogenic_two_zero_mapsTo hm hf (coordPart0_mem hm j)

/-- **[BDeSS06b, §5.3], p. 27**: `x¹ⱼ : 𝓜_{s,k} → 𝓜_{s,k+1}` (`s` even), `𝓜_{s+2,k−1}` (`s` odd,
`k ≥ 1`), `0` (`s` odd, `k = 0`), `m > 2`. -/
theorem section_5_3_action_1 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → (coordPart1 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k + 1)) ∧
    (Odd s → 1 ≤ k → (coordPart1 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 2) (k - 1)) ∧
    (Odd s → k = 0 → (coordPart1 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) :=
  chMonogenic_zero_two_mapsTo hm hf (coordPart1_mem hm j)

/-- **[BDeSS06b, §5.3], p. 27**: `x²ⱼ : 𝓜_{s,k} → 𝓜_{s−2,k+1}` (`s` even), `𝓜_{s,k−1}` (`s` odd,
`k ≥ 1`), `0` (`s` odd, `k = 0`), `m > 2`. -/
theorem section_5_3_action_2 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → (coordPart2 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 2) (k + 1)) ∧
    (Odd s → 1 ≤ k → (coordPart2 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k - 1)) ∧
    (Odd s → k = 0 → (coordPart2 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) :=
  chMonogenic_neg_two_zero_mapsTo hm hf (coordPart2_mem hm j)

/-- **[BDeSS06b, §5.3], p. 27**: `x³ⱼ : 𝓜_{s,k} → 𝓜_{s,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even,
`k = 0`), `𝓜_{s−2,k+1}` (`s` odd), `m > 2`. -/
theorem section_5_3_action_3 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → 1 ≤ k → (coordPart3 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k - 1)) ∧
    (Even s → k = 0 → (coordPart3 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) ∧
    (Odd s → (coordPart3 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 2) (k + 1)) :=
  chMonogenic_zero_neg_two_mapsTo hm hf (coordPart3_mem hm j)

/-- **[BDeSS06b, §5.3], p. 27**: `x⁴ⱼ : 𝓜_{s,k} → 𝓜_{s+1,k}`, `m > 2`. -/
theorem section_5_3_action_4 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (coordPart4 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 1) k :=
  chAntiMonogenic_zero_two_mapsTo hm hf (coordPart4_mem hm j)

/-- **[BDeSS06b, §5.3], p. 27**: `x⁵ⱼ : 𝓜_{s,k} → 𝓜_{s−1,k}`, `m > 2`. -/
theorem section_5_3_action_5 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (coordPart5 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 1) k :=
  chAntiMonogenic_neg_two_zero_mapsTo hm hf (coordPart5_mem hm j)

/-! ### §5.4: the operators `f ↦ ∂_{xⱼ} f` -/

/-- **[BDeSS06b, §5.4], p. 27**: `∂_{xⱼ} = −½(∂ eⱼ + eⱼ ∂)`. -/
theorem section_5_4_derivative (hm : 0 < m) (j : Fin m) :
    derivM hm j = -((1 / 2 : ℂ) • (diracM hm * cliffordGenM hm j + cliffordGenM hm j * diracM hm)) :=
  derivM_eq_half hm j

/-- **[BDeSS06b, §5.4], p. 27**: the CHM-decomposition of `∂_{xⱼ}` follows from those of `eⱼ` and
`∂`: `∂_{xⱼ} = ∂⁰ⱼ + ⋯ + ∂⁵ⱼ`, `m > 2`. -/
theorem section_5_4_decomposition (hm : 2 < m) (j : Fin m) :
    derivM (Nat.zero_lt_of_lt hm) j = derivPart0 (Nat.zero_lt_of_lt hm) j + derivPart1 (Nat.zero_lt_of_lt hm) j +
      derivPart2 (Nat.zero_lt_of_lt hm) j + derivPart3 (Nat.zero_lt_of_lt hm) j + derivPart4 (Nat.zero_lt_of_lt hm) j +
        derivPart5 (Nat.zero_lt_of_lt hm) j :=
  derivM_eq hm j

/-- **[BDeSS06b, §5.4], p. 27**: the results are completely similar to those of §5.3:
`∂⁰ⱼ ∈ χ⁺_{2,0}`, `∂¹ⱼ ∈ χ⁺_{0,2}`, `∂²ⱼ ∈ χ⁺_{−2,0}`, `∂³ⱼ ∈ χ⁺_{0,−2}`, `∂⁴ⱼ ∈ χ⁻_{0,2}`,
`∂⁵ⱼ ∈ χ⁻_{−2,0}`, which fixes their action on the `𝓜_{s,k}` as for `xⱼ`, `m > 2`. -/
theorem section_5_4_degrees (hm : 2 < m) (j : Fin m) :
    derivPart0 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 2 0 ∧
      derivPart1 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 2 ∧
      derivPart2 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m (-2) 0 ∧
      derivPart3 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 (-2) ∧
      derivPart4 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m 0 2 ∧
      derivPart5 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 0 :=
  ⟨derivPart0_mem hm j, derivPart1_mem hm j, derivPart2_mem hm j, derivPart3_mem hm j,
    derivPart4_mem hm j, derivPart5_mem hm j⟩

end CliffordAnalysis.BDeSS06b
