/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HarmonicScalarPart
public import CliffordAnalysis.Spherical.PolynomialCliffordHermiteMonogenicDecomposition

/-!
# The comparator challenge: [BDeSS06c]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2006CliffordHermitePolynomialFramework.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSS06c

variable {m : ℕ}

/-! ### §1: introduction -/

/-- **[BDeSS06c, §1], p. 2**: the homogeneous Clifford polynomials of degree `k` are eigenspaces of
the Euler operator, `E R_k = k R_k`. -/
theorem section_1_euler {k : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m k) : polynomialEuler f = k • f := sorry

/-- **[BDeSS06c, §1], p. 2**: every Clifford polynomial operator decomposes into homogeneous parts
`A_ℓ`, `A_ℓ 𝒫_k ⊂ 𝒫_{k+ℓ}`, determined by `[E, A_ℓ] = ℓA_ℓ`. -/
theorem section_1_homogeneous (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Aℓ : ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ ℓ, polynomialEulerRealEnd m * Aℓ ℓ - Aℓ ℓ * polynomialEulerRealEnd m = ((ℓ : ℤ) : ℝ) • Aℓ ℓ) ∧
      (∀ ℓ k, ∀ v ∈ homogeneousCliffordRealSubmodule m k,
        Aℓ ℓ v ∈ ⨆ (j : ℕ) (_ : (j : ℤ) = k + ℓ), homogeneousCliffordRealSubmodule m j) ∧
      ∀ v, (Function.support fun ℓ => Aℓ ℓ v).Finite ∧ A v = ∑ᶠ ℓ, Aℓ ℓ v := sorry

/-- **[BDeSS06c, §1], p. 2**: `Γ P_k = −k P_k` for `P_k ∈ M⁺_ℓ(k)`. -/
theorem section_1_gamma {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) :
    polynomialAngular M = -(k : ℝ) • M := sorry

/-- **[BDeSS06c, §1], p. 2**: `𝒫 = ⨁ M_{s,k}`, `M_{s,k} = {xˢ P_k : P_k ∈ M⁺_ℓ(k)}`, the
simultaneous eigenspaces of `E` and `Γ`, `m ≥ 1`. -/
theorem section_1_fischer (hm : 0 < m) :
    IsJointEigenDecomposition (polynomialEulerRealEnd m) polynomialAngularLinearMap (cliffordFischerPiece m)
      (cliffordFischerEigen m) := sorry

/-- **[BDeSS06c, §1], p. 2**: the sum `𝒫 = ⨁⊥ M_{s,k}` is orthogonal (for the Fischer form). -/
theorem section_1_fischer_orthogonal {i j : ℕ × ℕ} (hij : i ≠ j) {f g : CliffordPolynomial m}
    (hf : f ∈ cliffordFischerPiece m i) (hg : g ∈ cliffordFischerPiece m j) : cliffordFischerInner f g = 0 := sorry

/-- **[BDeSS06c, §1], p. 2**: the monogenic decomposition of a Clifford polynomial operator into
monogenic operators `A_{λ,κ}`, each transforming every `M_{s,k}` into one `M_{s',k'}`, `m ≥ 1`. -/
theorem section_1_monogenic (hm : 0 < m) (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Ap : ℤ × ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ p : ℤ × ℤ, IsLadder (polynomialEulerRealEnd m) polynomialAngularLinearMap (Ap p)
        ((p.1 : ℤ) : ℝ) ((p.2 : ℤ) : ℝ)) ∧
      (∀ p i, ∀ v ∈ cliffordFischerPiece m i, Ap p v ∈ ⨆ (j) (_ : (((cliffordFischerEigen m j).1 : ℤ) : ℝ) =
        ((cliffordFischerEigen m i).1 : ℤ) + ((p.1 : ℤ) : ℝ) ∧
          (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((cliffordFischerEigen m i).2 : ℤ) + ((p.2 : ℤ) : ℝ)),
            cliffordFischerPiece m j) ∧
      ∀ v, (Function.support fun p => Ap p v).Finite ∧ A v = ∑ᶠ p, Ap p v := sorry

/-! ### §2: Clifford analysis -/

/-- **[BDeSS06c, §2], p. 3**: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j =
      if j = k then -2 else 0 := sorry

/-- **[BDeSS06c, §2], p. 3**: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_2_laplace (f : CliffordPolynomial m) :
    polynomialDirac (polynomialDirac f) = -polynomialLaplacian f := sorry

/-- **[BDeSS06c, §2], p. 4**: the Euler operator `E = ∑ xⱼ∂ⱼ`. -/
theorem section_2_euler (f : CliffordPolynomial m) :
    polynomialEuler f =
      ∑ i, polynomialCoordinateMultiplication i (polynomialPartialDerivative i f) := sorry

/-- **[BDeSS06c, §2], p. 4**: the angular Dirac operator
`Γ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`. -/
theorem section_2_gamma :
    polynomialAngularLinearMap = -∑ i, ∑ j ∈ Finset.Ioi i,
      cliffordGenPoly m i * cliffordGenPoly m j *
        (coordPoly m i * partialPoly m j - coordPoly m j * partialPoly m i) := sorry

/-! ### §3: a basis for `𝒫` of generalized Clifford–Hermite polynomials -/

/-- **[BDeSS06c, §3], p. 4**: the `H_{s,m,k}(x) P_k^{(j)}(x)` constitute a basis for `𝒫`: the
Clifford polynomials are the internal direct sum of the `H_{s,k}`, `m ≥ 1`. -/
theorem section_3_basis (hm : 0 < m) : DirectSum.IsInternal (cliffordHermitePolyPiece m) := sorry

/-- **[BDeSS06c, §3], p. 4**: `H_{s,m,k}(x)` is a polynomial of degree `s` in `x` with real
coefficients depending on `k`; `H_{2s,m,k}` contains only even powers of `x`, `H_{2s+1,m,k}` only
odd ones. -/
theorem section_3_hermite_parity {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧
      cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P := sorry

/-- **[BDeSS06c, Proposition 3.1 (i)], p. 5**: `Γ(H_{s,m,k} P_k) = ψ_{s,k} H_{s,m,k} P_k`, with
`ψ_{s,k} = −k` for `s` even and `m − 1 + k` for `s` odd. -/
theorem proposition_3_1_i {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    polynomialAngular (cliffordHermite s P) =
      (if Even s then -(k : ℝ) else (m : ℝ) - 1 + k) • cliffordHermite s P := sorry

/-- **[BDeSS06c, Proposition 3.1 (ii)], p. 5**:
`(∂² + E)(H_{s,m,k} P_k) = (s + k) H_{s,m,k} P_k`. -/
theorem proposition_3_1_ii {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite s P)) +
        polynomialEuler (cliffordHermite s P) =
      ((s + k : ℕ) : ℝ) • cliffordHermite s P := sorry

/-- **[BDeSS06c, §3], pp. 4–5**: the `H_{s,k}` are simultaneous eigenspaces of `∂² + E` and `Γ`,
with distinct eigenvalues `(s + k, ψ_{s,k})`, `m ≥ 1`. -/
theorem section_3_eigenspaces (hm : 0 < m) :
    IsJointEigenDecomposition (pchOperator m) polynomialAngularLinearMap
      (cliffordHermitePolyPiece m) (cliffordFischerEigen m) := sorry

/-- **[BDeSS06c, §3], p. 5**: `Γ` commutes with `E` and with the Laplace operator. -/
theorem section_3_commute :
    Commute polynomialAngularLinearMap (polynomialDiracWeyl m).laplacian ∧
      Commute polynomialAngularLinearMap (polynomialEulerRealEnd m) := sorry

/-- **[BDeSS06c, Proposition 3.2], p. 5**: `[∂² + E, Γ] = 0`. -/
theorem proposition_3_2 :
    pchOperator m * polynomialAngularLinearMap = polynomialAngularLinearMap * pchOperator m := sorry

/-! ### §4: polynomial Clifford–Hermite-monogenic operators -/

/-- **[BDeSS06c, Definition 4.1 (i)], p. 5**: `A ∈ φ⁺_{λ,κ}` iff `[∂² + E, A] = λA` and
`[Γ, A] = κA`. -/
theorem definition_4_1_i {A : Module.End ℝ (CliffordPolynomial m)} {a b : ℝ} :
    A ∈ pchMonogenic m a b ↔ pchOperator m * A - A * pchOperator m = a • A ∧
      polynomialAngularLinearMap * A - A * polynomialAngularLinearMap = b • A := sorry

/-- **[BDeSS06c, Definition 4.1 (ii)], p. 5**: `B ∈ φ⁻_{λ,κ}` iff `[∂² + E, B] = λB` and
`ΓB = B(m − 1 − Γ) + κB`. -/
theorem definition_4_1_ii {B : Module.End ℝ (CliffordPolynomial m)} {a b : ℝ} :
    B ∈ pchAntiMonogenic m a b ↔ pchOperator m * B - B * pchOperator m = a • B ∧
      polynomialAngularLinearMap * B =
        B * ((m : Module.End ℝ (CliffordPolynomial m)) - 1 - polynomialAngularLinearMap) + b • B := sorry

/-- **[BDeSS06c, Remark 4.1], p. 5**: `∂² + E` is PCH-monogenic of degree `(0, 0)`. -/
theorem remark_4_1_operator : pchOperator m ∈ pchMonogenic m 0 0 := sorry

/-- **[BDeSS06c, Remark 4.1], p. 5**: `Γ` is PCH-monogenic of degree `(0, 0)`. -/
theorem remark_4_1_gamma : polynomialAngularLinearMap ∈ pchMonogenic m 0 0 := sorry

/-- **[BDeSS06c, Remark 4.1], p. 5**: `f ↦ xf` satisfies `Γx = x(m − 1 − Γ)`. -/
theorem remark_4_1_position :
    polynomialAngularLinearMap * polynomialPositionLinearMap = polynomialPositionLinearMap *
      ((m : Module.End ℝ (CliffordPolynomial m)) - 1 - polynomialAngularLinearMap) := sorry

/-- **[BDeSS06c, Remark 4.1], p. 5**: `f ↦ ∂f` satisfies `Γ∂ = ∂(m − 1 − Γ)`. -/
theorem remark_4_1_dirac_relation :
    polynomialAngularLinearMap * polynomialDiracLinearMap = polynomialDiracLinearMap *
      ((m : Module.End ℝ (CliffordPolynomial m)) - 1 - polynomialAngularLinearMap) := sorry

/-- **[BDeSS06c, Remark 4.1], p. 5**: `∂` is PCH-anti-monogenic of degree `(−1, 0)`. -/
theorem remark_4_1_dirac : polynomialDiracLinearMap ∈ pchAntiMonogenic m (-1) 0 := sorry

/-- **[BDeSS06c, Remark 4.1], p. 5**: the multiplication operator `x` is neither PCH-monogenic nor
PCH-anti-monogenic, `m ≥ 1`. -/
theorem remark_4_1_not (hm : 0 < m) (a b : ℝ) :
    polynomialPositionLinearMap ∉ pchMonogenic m a b ∧
      polynomialPositionLinearMap ∉ pchAntiMonogenic m a b := sorry

/-- **[BDeSS06c, Proposition 4.1 (i)], p. 6**: `A ∈ φ⁺_{λ,κ}`, `B ∈ φ⁺_{λ',κ'}` give
`AB, BA ∈ φ⁺_{λ+λ',κ+κ'}`. -/
theorem proposition_4_1_i {A B : Module.End ℝ (CliffordPolynomial m)} {a b c d : ℝ}
    (hA : A ∈ pchMonogenic m a b) (hB : B ∈ pchMonogenic m c d) :
    A * B ∈ pchMonogenic m (a + c) (b + d) ∧ B * A ∈ pchMonogenic m (a + c) (b + d) := sorry

/-- **[BDeSS06c, Proposition 4.1 (ii)], p. 6**: `A ∈ φ⁻_{λ,κ}`, `B ∈ φ⁻_{λ',κ'}` give
`AB ∈ φ⁺_{λ+λ',κ−κ'}` and `BA ∈ φ⁺_{λ+λ',κ'−κ}`. -/
theorem proposition_4_1_ii {A B : Module.End ℝ (CliffordPolynomial m)} {a b c d : ℝ}
    (hA : A ∈ pchAntiMonogenic m a b) (hB : B ∈ pchAntiMonogenic m c d) :
    A * B ∈ pchMonogenic m (a + c) (b - d) ∧ B * A ∈ pchMonogenic m (a + c) (d - b) := sorry

/-- **[BDeSS06c, Proposition 4.1 (iii)], p. 6**: `A ∈ φ⁺_{λ,κ}`, `B ∈ φ⁻_{λ',κ'}` give
`AB ∈ φ⁻_{λ+λ',κ+κ'}` and `BA ∈ φ⁻_{λ+λ',κ'−κ}`. -/
theorem proposition_4_1_iii {A B : Module.End ℝ (CliffordPolynomial m)} {a b c d : ℝ}
    (hA : A ∈ pchMonogenic m a b) (hB : B ∈ pchAntiMonogenic m c d) :
    A * B ∈ pchAntiMonogenic m (a + c) (b + d) ∧ B * A ∈ pchAntiMonogenic m (a + c) (d - b) := sorry

/-- **[BDeSS06c, Proposition 4.2], p. 6**: for `A ∈ φ^±_{λ,κ}` and `f ∈ H_{s,k}`, `Af ∈ H_{s',k'}`
for some `s'`, `k'` depending on `s`, `k`, `λ`, `κ` and `m`, `m ≥ 1`. -/
theorem proposition_4_2 (hm : 0 < m) (s k : ℕ) (a b : ℝ) :
    (∃ s' k' : ℕ, ∀ A ∈ pchMonogenic m a b, ∀ f ∈ cliffordHermitePolyPiece m (s, k),
      A f ∈ cliffordHermitePolyPiece m (s', k')) ∧
    (∃ s' k' : ℕ, ∀ B ∈ pchAntiMonogenic m a b, ∀ f ∈ cliffordHermitePolyPiece m (s, k),
      B f ∈ cliffordHermitePolyPiece m (s', k')) := sorry

/-- **[BDeSS06c, Proposition 4.2, proof], p. 6**: a PCH-monogenic operator maps `H_{s,k}` into the
sum of the `H_{s',k'}` of joint eigenvalue `(s + k + λ, ψ_{s,k} + κ)`, `m ≥ 1`. -/
theorem proposition_4_2_monogenic (hm : 0 < m) {a b : ℝ}
    {A : Module.End ℝ (CliffordPolynomial m)} (hA : A ∈ pchMonogenic m a b) {i : ℕ × ℕ}
    {f : CliffordPolynomial m} (hf : f ∈ cliffordHermitePolyPiece m i) :
    A f ∈ ⨆ (j) (_ : (((cliffordFischerEigen m j).1 : ℤ) : ℝ) = ((cliffordFischerEigen m i).1 : ℤ) + a ∧
      (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((cliffordFischerEigen m i).2 : ℤ) + b),
        cliffordHermitePolyPiece m j := sorry

/-- **[BDeSS06c, Proposition 4.2, proof], p. 6**: a PCH-anti-monogenic operator maps `H_{s,k}` into
the sum of the `H_{s',k'}` of joint eigenvalue `(s + k + λ, m − 1 − ψ_{s,k} + κ)`, `m ≥ 1`. -/
theorem proposition_4_2_antiMonogenic (hm : 0 < m) {a b : ℝ}
    {B : Module.End ℝ (CliffordPolynomial m)} (hB : B ∈ pchAntiMonogenic m a b) {i : ℕ × ℕ}
    {f : CliffordPolynomial m} (hf : f ∈ cliffordHermitePolyPiece m i) :
    B f ∈ ⨆ (j) (_ : (((cliffordFischerEigen m j).1 : ℤ) : ℝ) = ((cliffordFischerEigen m i).1 : ℤ) + a ∧
      (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((m : ℝ) - 1) - ((cliffordFischerEigen m i).2 : ℤ) + b),
        cliffordHermitePolyPiece m j := sorry

/-- **[BDeSS06c, §4], p. 6**: `𝒫 = ∑_{s,k} H_{s,k}`, `m ≥ 1`. -/
theorem section_4_space (hm : 0 < m) : ⨆ i, cliffordHermitePolyPiece m i = ⊤ := sorry

/-- **[BDeSS06c, Theorem 4.1], p. 6**: every Clifford polynomial operator admits a
PCHM-decomposition `A = ∑_{λ,κ}(A⁺_{λ,κ} + A⁻_{λ,κ})`, `A^±_{λ,κ} ∈ φ^±_{λ,κ}`, `m ≥ 1`. -/
theorem theorem_4_1 (hm : 0 < m) (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Ap Am : ℤ × ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ p : ℤ × ℤ, Ap p ∈ pchMonogenic m p.1 p.2 ∧ Am p ∈ pchAntiMonogenic m p.1 p.2) ∧
      ∀ f, (Function.support fun p => Ap p f + Am p f).Finite ∧ A f = ∑ᶠ p, (Ap p f + Am p f) := sorry

/-! ### §5.1: the operators `eⱼ` -/

/-- **[BDeSS06c, §5.1], p. 6**: `[∂² + E, eⱼ] = 0`. -/
theorem section_5_1_commute (k : Fin m) :
    pchOperator m * cliffordGenPoly m k - cliffordGenPoly m k * pchOperator m = 0 := sorry

/-- **[BDeSS06c, §5.1], p. 6**: for `m = 2`, `Γeⱼ = −eⱼΓ`. -/
theorem section_5_1_two_anticomm (k : Fin 2) :
    polynomialAngularLinearMap * cliffordGenPoly 2 k =
      -(cliffordGenPoly 2 k * polynomialAngularLinearMap) := sorry

/-- **[BDeSS06c, §5.1], p. 6**: for `m = 2`, `eⱼ ∈ φ⁻_{0,−1}`. -/
theorem section_5_1_two (k : Fin 2) : cliffordGenPoly 2 k ∈ pchAntiMonogenic 2 0 (-1) := sorry

/-- **[BDeSS06c, §5.1], p. 6**: `τⱼ = −(Γeⱼ + eⱼ(Γ − m + 2))`. -/
theorem section_5_1_tau (k : Fin m) :
    pchTau m k = -(polynomialAngularLinearMap * cliffordGenPoly m k +
      cliffordGenPoly m k *
        (polynomialAngularLinearMap - (m : Module.End ℝ (CliffordPolynomial m)) + 2)) := sorry

/-- **[BDeSS06c, §5.1], p. 6**: `δⱼ = [Γ, eⱼ] = Γeⱼ − eⱼΓ`. -/
theorem section_5_1_delta (k : Fin m) :
    pchDelta m k = polynomialAngularLinearMap * cliffordGenPoly m k -
      cliffordGenPoly m k * polynomialAngularLinearMap := sorry

/-- **[BDeSS06c, Lemma 5.1], p. 7**: `τⱼ ∈ φ⁺_{0,0}`. -/
theorem lemma_5_1_tau (k : Fin m) : pchTau m k ∈ pchMonogenic m 0 0 := sorry

/-- **[BDeSS06c, Lemma 5.1], p. 7**: `δⱼ ∈ φ⁻_{0,−1}`. -/
theorem lemma_5_1_delta (k : Fin m) : pchDelta m k ∈ pchAntiMonogenic m 0 (-1) := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`. -/
theorem section_5_1_sum (k : Fin m) :
    pchTau m k + pchDelta m k = cliffordGenPoly m k * pchGammaShift m := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `m − 2 − 2Γ` has the eigenvalues `2k + m − 2` (`s` even) and
`−(2k + m)` (`s` odd) on `H_{s,k}`. -/
theorem section_5_1_eigenvalues {i : ℕ × ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ cliffordHermitePolyPiece m i) : pchGammaShift m f = pchGammaShiftEigen m i • f := sorry

/-- **[BDeSS06c, §5.1], p. 7**: the eigenvalues of `m − 2 − 2Γ` are never zero for `m > 2`. -/
theorem section_5_1_eigenvalues_ne_zero (hm : 2 < m) (i : ℕ × ℕ) : pchGammaShiftEigen m i ≠ 0 := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `m − 2 − 2Γ` is invertible for `m > 2`. -/
theorem section_5_1_invertible (hm : 2 < m) : IsUnit (pchGammaShift m) := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `eⱼ = (τⱼ + δⱼ)(m − 2 − 2Γ)⁻¹ = E⁰ⱼ + E¹ⱼ`, `m > 2`. -/
theorem section_5_1_decomposition (hm : 2 < m) (k : Fin m) :
    cliffordGenPoly m k = (pchTau m k + pchDelta m k) * pchGammaShiftInv m ∧
      cliffordGenPoly m k = pchGenZero m k + pchGenOne m k := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `m − 2 − 2Γ` is PCH-monogenic of degree `(0, 0)`. -/
theorem section_5_1_shift_mem : pchGammaShift m ∈ pchMonogenic m 0 0 := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `(m − 2 − 2Γ)⁻¹ ∈ φ⁺_{0,0}`. -/
theorem section_5_1_inverse_mem : pchGammaShiftInv m ∈ pchMonogenic m 0 0 := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `E⁰ⱼ ∈ φ⁺_{0,0}`. -/
theorem section_5_1_zero_mem (k : Fin m) : pchGenZero m k ∈ pchMonogenic m 0 0 := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `E¹ⱼ ∈ φ⁻_{0,−1}`. -/
theorem section_5_1_one_mem (k : Fin m) : pchGenOne m k ∈ pchAntiMonogenic m 0 (-1) := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `E⁰ⱼ : H_{s,k} → H_{s,k}`. -/
theorem section_5_1_zero_mapsTo (hm : 2 < m) (k : Fin m) {s t : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ cliffordHermitePolyPiece m (s, t)) :
    pchGenZero m k f ∈ cliffordHermitePolyPiece m (s, t) := sorry

/-- **[BDeSS06c, §5.1], p. 7**: `E¹ⱼ : H_{s,k} → H_{s+1,k−1}` for `s` even and `k ≥ 1`, `0` for `s`
even and `k = 0`, `H_{s−1,k+1}` for `s` odd. -/
theorem section_5_1_one_mapsTo (hm : 2 < m) (k : Fin m) {s t : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ cliffordHermitePolyPiece m (s, t)) :
    (Even s → 1 ≤ t → pchGenOne m k f ∈ cliffordHermitePolyPiece m (s + 1, t - 1)) ∧
    (Even s → t = 0 → pchGenOne m k f = 0) ∧
    (Odd s → pchGenOne m k f ∈ cliffordHermitePolyPiece m (s - 1, t + 1)) := sorry

/-! ### §5.2: the operators `∂ⱼ` -/

/-- **[BDeSS06c, §5.2], p. 7**: `∂ⱼ = −½(∂eⱼ + eⱼ∂)`. -/
theorem section_5_2_partial (k : Fin m) :
    partialPoly m k = -(1 / 2 : ℝ) • (polynomialDiracLinearMap * cliffordGenPoly m k +
      cliffordGenPoly m k * polynomialDiracLinearMap) := sorry

/-- **[BDeSS06c, §5.2], p. 7**: the PCHM-decomposition
`∂ⱼ = −½(∂(E⁰ⱼ + E¹ⱼ) + (E⁰ⱼ + E¹ⱼ)∂) = ∂⁰ⱼ + ∂¹ⱼ + ∂²ⱼ`, `m > 2`. -/
theorem section_5_2_decomposition (hm : 2 < m) (k : Fin m) :
    partialPoly m k = -(1 / 2 : ℝ) • (polynomialDiracLinearMap * (pchGenZero m k + pchGenOne m k) +
      (pchGenZero m k + pchGenOne m k) * polynomialDiracLinearMap) ∧
    partialPoly m k = pchPartialZero m k + pchPartialOne m k + pchPartialTwo m k := sorry

/-- **[BDeSS06c, §5.2], p. 7**: `∂⁰ⱼ = −½∂E¹ⱼ ∈ φ⁺_{−1,+1}`. -/
theorem section_5_2_zero (k : Fin m) : pchPartialZero m k ∈ pchMonogenic m (-1) 1 := sorry

/-- **[BDeSS06c, §5.2], p. 7**: `∂¹ⱼ = −½(∂E⁰ⱼ + E⁰ⱼ∂) ∈ φ⁻_{−1,0}`. -/
theorem section_5_2_one (k : Fin m) : pchPartialOne m k ∈ pchAntiMonogenic m (-1) 0 := sorry

/-- **[BDeSS06c, §5.2], p. 7**: `∂²ⱼ = −½E¹ⱼ∂ ∈ φ⁺_{−1,−1}`. -/
theorem section_5_2_two (k : Fin m) : pchPartialTwo m k ∈ pchMonogenic m (-1) (-1) := sorry

/-! ### §5.3: the operators `xⱼ` -/

/-- **[BDeSS06c, Lemma 5.2], p. 8**: `γ = x − ∂ ∈ φ⁻_{1,0}`. -/
theorem lemma_5_2 : cliffordHermiteStep m ∈ pchAntiMonogenic m 1 0 := sorry

/-- **[BDeSS06c, §5.3], p. 8**: the PCHM-decomposition `x = γ + ∂`. -/
theorem section_5_3_position :
    polynomialPositionLinearMap = cliffordHermiteStep m +
      (polynomialDiracLinearMap : Module.End ℝ (CliffordPolynomial m)) := sorry

/-- **[BDeSS06c, §5.3], p. 8**: `xⱼ = −½(xeⱼ + eⱼx)`. -/
theorem section_5_3_coord (k : Fin m) :
    coordPoly m k = -(1 / 2 : ℝ) • (polynomialPositionLinearMap * cliffordGenPoly m k +
      cliffordGenPoly m k * polynomialPositionLinearMap) := sorry

/-- **[BDeSS06c, §5.3], p. 8**: the PCHM-decomposition of `xⱼ` follows from those of `eⱼ` and `x`:
`xⱼ = −½γE¹ⱼ − ½(γE⁰ⱼ + E⁰ⱼγ) − ½E¹ⱼγ + ∂⁰ⱼ + ∂¹ⱼ + ∂²ⱼ`, `m > 2`. -/
theorem section_5_3_decomposition (hm : 2 < m) (k : Fin m) :
    coordPoly m k = pchCoordZero m k + pchCoordOne m k + pchCoordTwo m k +
      (pchPartialZero m k + pchPartialOne m k + pchPartialTwo m k) := sorry

/-- **[BDeSS06c, §5.3], p. 8**: `−½γE¹ⱼ ∈ φ⁺_{1,1}`. -/
theorem section_5_3_zero (k : Fin m) : pchCoordZero m k ∈ pchMonogenic m 1 1 := sorry

/-- **[BDeSS06c, §5.3], p. 8**: `−½(γE⁰ⱼ + E⁰ⱼγ) ∈ φ⁻_{1,0}`. -/
theorem section_5_3_one (k : Fin m) : pchCoordOne m k ∈ pchAntiMonogenic m 1 0 := sorry

/-- **[BDeSS06c, §5.3], p. 8**: `−½E¹ⱼγ ∈ φ⁺_{1,−1}`. -/
theorem section_5_3_two (k : Fin m) : pchCoordTwo m k ∈ pchMonogenic m 1 (-1) := sorry

end CliffordAnalysis.Comparator.BDeSS06c
