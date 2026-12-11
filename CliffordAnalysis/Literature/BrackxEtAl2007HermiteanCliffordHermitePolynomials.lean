/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.CliffordHermiteOrthogonality
public import CliffordAnalysis.Hermitian.ComplexStructureCover
public import CliffordAnalysis.Hermitian.CliffordHermiteFunctions

/-!
# [BDeSDeSS07]: Hermitean Clifford–Hermite polynomials

F. Brackx, H. De Schepper, N. De Schepper and F. Sommen, "Hermitean Clifford–Hermite
polynomials," Adv. Appl. Clifford Algebras 17 (2007), no. 3, 311–330, DOI
10.1007/s00006-007-0032-0. Read on the authors' 21-page preprint in the corpus, whose page numbers
the docstrings give (the published pagination is 311–330).

The setting is the Toolbox's [BDeSS08b] (`Literature/BrackxEtAl2008HermiteanToolbox.lean`):
`ℂ_{2n} = ℂ ⊗ Cl_{0,2n}` (`complexEucGens`), the Witt basis `𝔣ⱼ`, `𝔣ⱼ†`, the smooth `ℂ_{2n}`-valued
functions on `ℝ^{2n}` (`cliffordSmoothFun (n + n)`) with the operators of `smoothDiracWeylC (n + n)`,
the Hermitean conjugation `cliffordDagger` on values. The four types `H_{2p+1}^{(1)}`, `H_{2p+1}^{(2)}`,
`H_{2p+2}^{(3)}`, `H_{2p+2}^{(4)}` are `hCliffordHermiteOdd₁`, `hCliffordHermiteOdd₂`,
`hCliffordHermiteEven₁`, `hCliffordHermiteEven₂` of [BDeSS05c] (`Hermitian/CliffordHermite.lean`):
`(∂_z† − ½z)Δ'ᵖ 1`, …, `Δ' = ∑ₐ (∂ₐ − ξₐ)²` the Gaussian shift of `Δ`, so that (4.1) is the
Rodrigues formula. The radial `H_ℓ(X)` of §2 is `(−∂_X')^ℓ 1`, `∂_X' = ∂_X − X`, in §4, and the
Clifford polynomial `cliffordHermite ℓ 1 = (X − ∂_X)^ℓ 1` of `Polynomial/CliffordHermite.lean` in the
recall of §2. The Hermitean Clifford–Hermite functions of §5 are `Ψ[H] = e^{−|ξ|²/2} H(√2 ξ)`
(`Hermitian/CliffordHermiteFunctions.lean`): `(−½z + ∂_z†)Ψ = √2Ψ(−½z + ∂_z†)` and
`(½z + ∂_z†)Ψ = √2Ψ∂_z†` turn the creation relations into (4.3) and the annihilation relations into
those of `∂_z`, `∂_z†` on the four types over the vacua `1` and `β`
(`ClassicalAnalysis/DiracWeyl/HermitianCliffordHermiteAnnihilation.lean`). New here: the
Laguerre forms (4.4)–(4.6) in any Dirac–Weyl system on a vacuum
(`ClassicalAnalysis/DiracWeyl/HermitianCliffordHermiteLaguerre.lean`, with the radial integrals of
Lemma 4.1), and the Gaussian pairing `⟨f, g⟩ = ∫ e^{−|ξ|²/2} f(ξ)† g(ξ) dξ` with the orthogonality
(`Hermitian/CliffordHermiteOrthogonality.lean`): Gaussian integration by parts makes
`∂_z† − ½z` adjoint to `−∂_z`, `∂_z − ½z†` to `−∂_z†` and `Δ'` to `Δ`, so the polynomials of
degree `< ℓ` are orthogonal to the type of degree `ℓ`, and `∂_z† H^{(1)} = 0 = ∂_z H^{(2)}` gives the
mixed odd case.

Where the formal statement departs from the paper:

* §3, p. 6: `Ũ(n) = {s ∈ Spin(2n) : ∃ θ ≥ 0, sI = e^{−iθ}I}` is stated as [BBDeSESS07]'s
  `s̄I = e^{−iθ}I`, `θ > 0` (`mem_spinJ_iff`): the same set, `s̄ = s⁻¹` and `θ ↦ 2πk − θ`;
* §4, p. 8: the even types printed `H_{2p+1}^{(3)}`, `H_{2p+1}^{(4)}` in their definition are of
  degree `2p + 2` and named `H_{2p+2}^{(3)}`, `H_{2p+2}^{(4)}` everywhere after: read so; p. 9:
  "`H_2^{(1)} = −½z†`" is `H_1^{(2)}`;
* §4, p. 10: `L_p^{n−1}(½|z|²)` etc. are polynomials in `M = ½|z|²` applied to `1` (`radOp`);
  `H̃_{2p}`, `K̃_{2p}` are `hTildeFun`, `kTildeFun` (and `hTildeReal`, `kTildeReal` as real
  polynomials in `u = ½r²`, where Lemma 4.1 writes `K̃_{2p}(½r²)`); "polynomial of degree `p` in
  `z†z`" is stated as one in `|z|²`, the same on `z` by `z z = 0`;
* (4.7), p. 11: the unbound `q` is read as `p`;
* Lemma 4.2, Corollaries 4.3–4.4 (pp. 12–13) are stated with the pairing of Propositions 4.5–4.7;
  for the scalar `H̃`, `K̃` the `†` is immaterial;
* Proposition 4.5 holds for all `p, q` when `i ≠ j`, Proposition 4.6 for `i ≠ j` only when `p ≠ q`
  (`proposition_4_6_printed`);
* §2, p. 3: "`H_{2p} = H̃_{2p} − 2pH̃_{2p−2}`" is stated at `p + 1` as the identity of the Laguerre
  forms (2.1)–(2.2), `2^{p+1}(p + 1)! L_{p+1}^{m/2−1} = 2^{p+1}(p + 1)! L_{p+1}^{m/2} −
  (2p + 2)2ᵖp! L_p^{m/2}`; (2.3) is the Gaussian pairing `hermiteInner`;
* §5, pp. 16–19: "`Ψβ`" (`Ψ_{2p+1}^{(2)}β`, `Ψ_{2p+1}^{(1)}(n + p − β + 1)`, …) is right multiplication
  by `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` (`smoothRightBeta`), while the `β` printed on the left of `Ψ^{(3)}`, `Ψ^{(4)}` is left
  multiplication (`spinEuler`); the relations printed for `Ψ_{2p}^{(3)}`, `Ψ_{2p}^{(4)}` (and so for
  `Ψ_{2p+1}^{(1)}`, `Ψ_{2p+1}^{(2)}` with `p ≥ 1`) are stated with `p + 1` for `p`, the even functions
  being `Ψ_{2p+2}`; the Rodrigues formulae are stated as `∂_z†Δᵖ e^{−|z|²} =
  2^{p+½}e^{−|z|²/2}Ψ_{2p+1}^{(1)}`, …; "the HCHF of even order are real valued, those of odd order are
  vector valued" is read as the structure they inherit from (4.4)–(4.6) through `Ψ`
  (`section_5_definition`); the matrices act on matrices of functions entrywise (`opMatApply`).

This file is [BDeSDeSS07]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem MeasureTheory

open scoped TensorProduct

namespace CliffordAnalysis.BDeSDeSS07

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

/-! §2: the radial Clifford–Hermite polynomials (recall) -/

section Radial

variable {m : ℕ}

/-- **[BDeSDeSS07, §2], p. 3**: the radial Clifford–Hermite polynomial
`H_ℓ(X) = e^{|X|²/2}(−∂_X)^ℓ e^{−|X|²/2}` is `(X − ∂_X)^ℓ 1`, the library's `cliffordHermite ℓ 1`. -/
theorem section_2_rodrigues (ℓ : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite ℓ (CliffordPolynomial.ofClifford 1)) x =
      ((-1) ^ ℓ * Real.exp (euclideanNormSq x / 2)) •
        (smoothDirac^[ℓ] (fun y => Real.exp (-euclideanNormSq y / 2) •
          (1 : EuclideanCliffordAlgebra m))) x := by
  rw [← cliffordHermiteRadial_zero, cliffordHermiteRadial_zero_eq_rodrigues]

/-- **[BDeSDeSS07, §2], p. 3**: the creation operator `X − ∂_X`, `H_ℓ = (X − ∂_X)[H_{ℓ−1}] =
(X − ∂_X)^ℓ[1]`. -/
theorem section_2_creation (ℓ : ℕ) :
    cliffordHermite (ℓ + 1) (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
        polynomialPosition (cliffordHermite ℓ (CliffordPolynomial.ofClifford 1)) -
          polynomialDirac (cliffordHermite ℓ (CliffordPolynomial.ofClifford 1)) ∧
      cliffordHermite ℓ (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
        (cliffordHermiteStep m ^ ℓ) (CliffordPolynomial.ofClifford 1) :=
  ⟨cliffordHermite_succ ℓ _, rfl⟩

/-- **[BDeSDeSS07, §2], p. 3**: the constants `C_{2p} = 2p`, `C_{2p+1} = 2p + m`. -/
theorem section_2_constants (p : ℕ) :
    positionPowerDiracConstant m 0 (2 * p) = 2 * p ∧
      positionPowerDiracConstant m 0 (2 * p + 1) = 2 * p + m :=
  positionPowerDiracConstant_zero_radial p

/-- **[BDeSDeSS07, §2], p. 3**: the annihilation operator `∂_X`, `∂_X[H_ℓ] = −C_ℓ H_{ℓ−1}`. -/
theorem section_2_annihilation (ℓ : ℕ) :
    polynomialDirac (cliffordHermite (ℓ + 1) (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) =
      -(positionPowerDiracConstant m 0 (ℓ + 1) • cliffordHermite ℓ (CliffordPolynomial.ofClifford 1)) :=
  polynomialDirac_cliffordHermite_succ (CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (polynomialDirac_ofClifford 1) ℓ

/-- **[BDeSDeSS07, §2], pp. 3–4**: the `H_ℓ` are eigenfunctions of `X∂_X − ∂_X X`,
`(X∂_X − ∂_X X)[H_ℓ] = α_ℓ H_ℓ` with `α_{2p} = m`, `α_{2p+1} = −m + 2`. -/
theorem section_2_eigen (p : ℕ) :
    polynomialPosition (polynomialDirac (cliffordHermite (2 * p)
          (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)))) -
        polynomialDirac (polynomialPosition (cliffordHermite (2 * p) (CliffordPolynomial.ofClifford 1))) =
      (m : ℝ) • cliffordHermite (2 * p) (CliffordPolynomial.ofClifford 1) ∧
    polynomialPosition (polynomialDirac (cliffordHermite (2 * p + 1)
          (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)))) -
        polynomialDirac (polynomialPosition (cliffordHermite (2 * p + 1)
          (CliffordPolynomial.ofClifford 1))) =
      (-(m : ℝ) + 2) • cliffordHermite (2 * p + 1) (CliffordPolynomial.ofClifford 1) :=
  polynomialPosition_polynomialDirac_sub_cliffordHermite_one p

/-- **[BDeSDeSS07, §2], p. 4**: the differential equation
`∂_X²[H_ℓ] − X∂_X[H_ℓ] − C_ℓ H_ℓ = 0`. -/
theorem section_2_ode (ℓ : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite ℓ
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)))) -
      polynomialPosition (polynomialDirac (cliffordHermite ℓ (CliffordPolynomial.ofClifford 1))) -
        positionPowerDiracConstant m 0 ℓ • cliffordHermite ℓ (CliffordPolynomial.ofClifford 1) = 0 :=
  sub_eq_zero.2 (polynomialDirac_sub_polynomialPosition_cliffordHermite
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1) ℓ)

/-- **(2.1)** [BDeSDeSS07, §2], p. 4: `H_{2p}(X) = 2ᵖ p! L_p^{m/2−1}(½|X|²)` and
`H_{2p+1}(X) = 2ᵖ p! L_p^{m/2}(½|X|²) X`. -/
theorem equation_2_1 (p : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p)
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (euclideanNormSq x / 2)) •
        (1 : EuclideanCliffordAlgebra m) ∧
    cliffordPolynomialRealize m (cliffordHermite (2 * p + 1)
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((m : ℝ) / 2) p).eval (euclideanNormSq x / 2)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermite_one_laguerre p x

/-- **(2.2)** [BDeSDeSS07, §2], p. 4, with p. 3: `H̃_{2p}(X) = 2ᵖ p! L_p^{m/2}(½|X|²)` is the scalar factor
of `H_{2p+1} = X H̃_{2p}`, and `H_{2p+2} = H̃_{2p+2} − (2p + 2)H̃_{2p}`. -/
theorem equation_2_2 (p : ℕ) (u : ℝ) :
    2 ^ (p + 1) * (p + 1).factorial * (generalizedLaguerre ((m : ℝ) / 2 - 1) (p + 1)).eval u =
      2 ^ (p + 1) * (p + 1).factorial * (generalizedLaguerre ((m : ℝ) / 2) (p + 1)).eval u -
        (2 * p + 2) * (2 ^ p * p.factorial * (generalizedLaguerre ((m : ℝ) / 2) p).eval u) :=
  two_pow_mul_factorial_generalizedLaguerre_sub_one _ p u

/-- **(2.3)** [BDeSDeSS07, §2], p. 4: `∫ \overline{H_ℓ(X)} H_t(X) e^{−|X|²/2} dV(X) = γ_ℓ δ_{ℓ,t}`
(`hermiteInner`), `m ≥ 1`. -/
theorem equation_2_3 (hm : 0 < m) (ℓ t : ℕ) :
    hermiteInner (cliffordHermite ℓ (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)))
        (cliffordHermite t (CliffordPolynomial.ofClifford 1)) =
      if ℓ = t then cliffordHermiteTransformConst m ℓ 0 • (1 : EuclideanCliffordAlgebra m) else 0 :=
  hermiteInner_cliffordHermite_one hm ℓ t

/-- **[BDeSDeSS07, §2], p. 4**: `γ_{2p} = 2^{2p+m/2} p! π^{m/2} Γ(m/2 + p)/Γ(m/2)` and
`γ_{2p+1} = 2^{2p+m/2+1} p! π^{m/2} Γ(m/2 + p + 1)/Γ(m/2)`. -/
theorem section_2_gamma (p : ℕ) :
    cliffordHermiteTransformConst m (2 * p) 0 =
        2 ^ (2 * (p : ℝ) + m / 2) * p.factorial * Real.pi ^ ((m : ℝ) / 2) *
          Real.Gamma ((m : ℝ) / 2 + p) / Real.Gamma ((m : ℝ) / 2) ∧
      cliffordHermiteTransformConst m (2 * p + 1) 0 =
        2 ^ (2 * (p : ℝ) + m / 2 + 1) * p.factorial * Real.pi ^ ((m : ℝ) / 2) *
          Real.Gamma ((m : ℝ) / 2 + p + 1) / Real.Gamma ((m : ℝ) / 2) :=
  ⟨cliffordHermiteTransformConst_two_mul_zero p, cliffordHermiteTransformConst_two_mul_add_one_zero p⟩

end Radial

/-! §3: the Hermitean setting (recall) -/

/-- **[BDeSDeSS07, §3], p. 5**: the Witt basis is isotropic, `𝔣ⱼ² = 0 = (𝔣ⱼ†)²`, with the Grassmann
identities `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†` and the duality identities `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem section_3_witt (j k : Fin n) :
    (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).witt j = 0 ∧
      (complexEucGens (n + n)).wittDagger j * (complexEucGens (n + n)).wittDagger j = 0 ∧
      (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).witt k +
        (complexEucGens (n + n)).witt k * (complexEucGens (n + n)).witt j = 0 ∧
      (complexEucGens (n + n)).wittDagger j * (complexEucGens (n + n)).wittDagger k +
        (complexEucGens (n + n)).wittDagger k * (complexEucGens (n + n)).wittDagger j = 0 ∧
      (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger k +
        (complexEucGens (n + n)).wittDagger k * (complexEucGens (n + n)).witt j =
          if j = k then 1 else 0 :=
  ⟨(complexEucGens (n + n)).witt_mul_self j, (complexEucGens (n + n)).wittDagger_mul_self j,
    (complexEucGens (n + n)).witt_anticomm j k, (complexEucGens (n + n)).wittDagger_anticomm j k,
    (complexEucGens (n + n)).witt_mul_wittDagger_add j k⟩

/-- **[BDeSDeSS07, §3], p. 5**: `∂_X = 2(∂_z† − ∂_z)`, with `∂_z† = (∂_z)†` through
`(𝔣ⱼ)† = 𝔣ⱼ†`. -/
theorem section_3_dirac :
    (𝒮).dirac = (2 : ℂ) • ((𝒮).hDiracDagger - (𝒮).hDirac) ∧
      ∀ j : Fin n, complexCliffordConj (n + n) (hermWitt j) = hermWittDagger j :=
  ⟨(𝒮).dirac_eq, complexCliffordConj_hermWitt⟩

/-- **[BDeSDeSS07, §3], p. 6**: the `Iⱼ = 𝔣ⱼ𝔣ⱼ†` are mutually commuting idempotents, and
`I = I₁ ⋯ Iₙ` satisfies `I² = I`, `I† = I`. -/
theorem section_3_idempotent (j k : Fin n) :
    (complexEucGens (n + n)).wittIdem j * (complexEucGens (n + n)).wittIdem j =
        (complexEucGens (n + n)).wittIdem j ∧
      Commute ((complexEucGens (n + n)).wittIdem j) ((complexEucGens (n + n)).wittIdem k) ∧
      (complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).hermIdem =
        (complexEucGens (n + n)).hermIdem ∧
      complexCliffordConj (n + n) (complexEucGens (n + n)).hermIdem = (complexEucGens (n + n)).hermIdem :=
  ⟨wittIdem_mul_self j, wittIdem_commute j k,
    (complexEucGens (n + n)).hermIdem_mul_hermIdem, complexCliffordConj_hermIdem⟩

/-- **[BDeSDeSS07, §3], p. 6**: `Ũ(n)` is the group of the `s ∈ Spin(2n)` with `s̄I = e^{−iθ}I`. -/
theorem section_3_unitary (s : EuclideanCliffordAlgebra (n + n)) :
    s ∈ spinJ n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ ∃ θ : ℝ, 0 < θ ∧
      oneTmul (star s) * (complexEucGens (n + n)).hermIdem =
        Complex.exp (-(θ * Complex.I)) • (complexEucGens (n + n)).hermIdem :=
  mem_spinJ_iff

/-- **[BDeSDeSS07, §3], pp. 6–7**: `[∂_z, L(s)] = 0 = [∂_z†, L(s)]` for `s ∈ Ũ(n)`. -/
theorem section_3_invariance {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ spinJ n) :
    (𝒮).hDirac * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDirac ∧
      (𝒮).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDiracDagger :=
  ⟨hDirac_comm_smoothSpinL (mem_unitarySpin_of_mem_spinJ hs),
    hDiracDagger_comm_smoothSpinL (mem_unitarySpin_of_mem_spinJ hs)⟩

/-! §4: the Hermitean Clifford–Hermite polynomials -/

/-- **[BDeSDeSS07, §4], p. 7**: `∂_z² = 0 = ∂_z†²` and `Δ = 4(∂_z∂_z† + ∂_z†∂_z)`. -/
theorem section_4_isotropy :
    (𝒮).hDirac * (𝒮).hDirac = 0 ∧ (𝒮).hDiracDagger * (𝒮).hDiracDagger = 0 ∧
      (𝒮).laplacian = (4 : ℂ) • ((𝒮).hDirac * (𝒮).hDiracDagger + (𝒮).hDiracDagger * (𝒮).hDirac) :=
  ⟨(𝒮).hDirac_mul_hDirac, (𝒮).hDiracDagger_mul_hDiracDagger, (𝒮).laplacian_eq⟩

/-- **(4.1)** [BDeSDeSS07, §4], pp. 7–8: the four Rodrigues formulae `D_ℓ(∂_z, ∂_z†)e^{−|z|²/2} =
H_ℓ e^{−|z|²/2}` with `D = ∂_z†Δᵖ, ∂_zΔᵖ, ∂_z∂_z†Δᵖ, ∂_z†∂_zΔᵖ`. -/
theorem equation_4_1 (p : ℕ) :
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₁ n p) ∧
    ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₂ n p) ∧
    ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₁ n p) ∧
    ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₂ n p) :=
  hCliffordHermite_rodrigues p

/-- **[BDeSDeSS07, §4], pp. 7–8**: `(H_{2p+1}^{(1)})† = H_{2p+1}^{(2)}` (mutually adjoint) and
`(H_{2p+2}^{(3)})† = H_{2p+2}^{(3)}`, `(H_{2p+2}^{(4)})† = H_{2p+2}^{(4)}` (self-adjoint). -/
theorem section_4_conjugation (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (hCliffordHermiteOdd₁ n p ξ) = hCliffordHermiteOdd₂ n p ξ ∧
      cliffordDagger (n + n) (hCliffordHermiteEven₁ n p ξ) = hCliffordHermiteEven₁ n p ξ ∧
      cliffordDagger (n + n) (hCliffordHermiteEven₂ n p ξ) = hCliffordHermiteEven₂ n p ξ :=
  ⟨(cliffordDagger_odd p ξ).1, (cliffordDagger_even p ξ).1, (cliffordDagger_even p ξ).2⟩

/-- **(4.2)** [BDeSDeSS07, §4], p. 8: `H_{2p+1}^{(1)} = (−1)ᵖ(−½z + ∂_z†)[H_{2p}(X)]`, … with the
radial `H_{2p} = (−∂_X')^{2p} 1`. -/
theorem equation_4_2 (p : ℕ) :
    hCliffordHermiteOdd₁ n p = ((-1 : ℂ) ^ p) • ((𝒮).gaussShift.hDiracDagger
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) ∧
    hCliffordHermiteOdd₂ n p = ((-1 : ℂ) ^ p) • ((𝒮).gaussShift.hDirac
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) ∧
    hCliffordHermiteEven₁ n p = ((-1 : ℂ) ^ p) • (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger)
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) ∧
    hCliffordHermiteEven₂ n p = ((-1 : ℂ) ^ p) • (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac)
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)))) :=
  hCliffordHermite_radial p

/-- **(4.3)** [BDeSDeSS07, §4], pp. 8–9: `H_{2p+2}^{(3)} = (−½z† + ∂_z)H_{2p+1}^{(1)}`,
`H_{2p+2}^{(4)} = (−½z + ∂_z†)H_{2p+1}^{(2)}`, conversely `H_{2p+1}^{(1)} = 4(−½z + ∂_z†)H_{2p}^{(3)}`,
`H_{2p+1}^{(2)} = 4(−½z† + ∂_z)H_{2p}^{(4)}`, and the recurrences within each type. -/
theorem equation_4_3 (p : ℕ) :
    hCliffordHermiteEven₁ n p = (𝒮).gaussShift.hDirac (hCliffordHermiteOdd₁ n p) ∧
    hCliffordHermiteEven₂ n p = (𝒮).gaussShift.hDiracDagger (hCliffordHermiteOdd₂ n p) ∧
    hCliffordHermiteOdd₁ n (p + 1) = (4 : ℂ) • (𝒮).gaussShift.hDiracDagger (hCliffordHermiteEven₁ n p) ∧
    hCliffordHermiteOdd₂ n (p + 1) = (4 : ℂ) • (𝒮).gaussShift.hDirac (hCliffordHermiteEven₂ n p) ∧
    hCliffordHermiteOdd₁ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) (hCliffordHermiteOdd₁ n p) ∧
    hCliffordHermiteOdd₂ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) (hCliffordHermiteOdd₂ n p) ∧
    hCliffordHermiteEven₁ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) (hCliffordHermiteEven₁ n p) ∧
    hCliffordHermiteEven₂ n (p + 1) = (4 : ℂ) •
      ((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) (hCliffordHermiteEven₂ n p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hCliffordHermite_recurrence (n := n) p
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **[BDeSDeSS07, §4], p. 9**: `H₁^{(1)} = −½z`, `H₁^{(2)} = −½z†` (printed `H₂^{(1)}`),
`H₂^{(3)} = (−½z† + ∂_z)[−½z]`, `H₂^{(4)} = (−½z + ∂_z†)[−½z†]`, and the closed forms
`H_{2p+1}^{(1)} = 4ᵖ((−½z + ∂_z†)(−½z† + ∂_z))ᵖ[−½z]`, … -/
theorem section_4_closed (p : ℕ) :
    hCliffordHermiteOdd₁ n 0 = (-(1 / 2 : ℂ)) • (𝒮).hz (smoothOneC (n + n)) ∧
    hCliffordHermiteOdd₂ n 0 = (-(1 / 2 : ℂ)) • (𝒮).hzDagger (smoothOneC (n + n)) ∧
    hCliffordHermiteEven₁ n 0 = (𝒮).gaussShift.hDirac (hCliffordHermiteOdd₁ n 0) ∧
    hCliffordHermiteEven₂ n 0 = (𝒮).gaussShift.hDiracDagger (hCliffordHermiteOdd₂ n 0) ∧
    hCliffordHermiteOdd₁ n p = ((4 : ℂ) ^ p) •
      (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDirac) ^ p) (hCliffordHermiteOdd₁ n 0) ∧
    hCliffordHermiteOdd₂ n p = ((4 : ℂ) ^ p) •
      (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDiracDagger) ^ p) (hCliffordHermiteOdd₂ n 0) :=
  hCliffordHermite_closed p

/-- **(4.4)** [BDeSDeSS07, §4], p. 10: `H_{2p+1}^{(1)} = (−1)^{p−1}2^{p−1}p! z L_pⁿ(½|z|²) =
(−1)ᵖ(−½z)H̃_{2p}(X)`, and `H_{2p+1}^{(2)} = (−1)ᵖ(−½z†)H̃_{2p}(X)`. -/
theorem equation_4_4 (p : ℕ) :
    hCliffordHermiteOdd₁ n p = ((-1 : ℂ) ^ p * (-1 / 2)) • (𝒮).hz (hTildeFun n p) ∧
      hCliffordHermiteOdd₂ n p = ((-1 : ℂ) ^ p * (-1 / 2)) • (𝒮).hzDagger (hTildeFun n p) :=
  odd_eq_hTildeFun p

/-- **(4.5), (4.6)** [BDeSDeSS07, §4], pp. 10–11: `H_{2p+2}^{(3)} = z†z K̃_{2p}(X) +
(−1)^{p+1}½ β H̃_{2p}(X)` and `H_{2p+2}^{(4)} = z z† K̃_{2p}(X) + (−1)^{p+1}½ (n − β) H̃_{2p}(X)`,
`K̃_{2p} = (−1)ᵖ 2^{p−2} p! L_p^{n+1}(½|X|²)`. -/
theorem equation_4_5_4_6 (p : ℕ) :
    hCliffordHermiteEven₁ n p = (𝒮).hzDagger ((𝒮).hz (kTildeFun n p)) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (𝒮).spinEuler (hTildeFun n p) ∧
    hCliffordHermiteEven₂ n p = (𝒮).hz ((𝒮).hzDagger (kTildeFun n p)) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) •
        ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler) (hTildeFun n p) :=
  even_eq_kTildeFun p

/-- **(4.7)** [BDeSDeSS07, §4], p. 11: `H_{2p+2}^{(3)} + H_{2p+2}^{(4)} = r²K̃_{2p} +
½(−1)^{p+1} n H̃_{2p} = (−1)^{p+1}¼ H_{2p+2}`. -/
theorem equation_4_7 (p : ℕ) :
    hCliffordHermiteEven₁ n p + hCliffordHermiteEven₂ n p =
        (𝒮).hNormSq (kTildeFun n p) + ((1 / 2 : ℂ) * (-1) ^ (p + 1) * n) • hTildeFun n p ∧
      hCliffordHermiteEven₁ n p + hCliffordHermiteEven₂ n p =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4)) • (((𝒮).gaussShift.dirac) ^ (2 * p + 2)) (smoothOneC (n + n)) :=
  ⟨even_add_eq_kTildeFun p, even_add_eq_rchp p⟩

/-- **Lemma 4.1** [BDeSDeSS07, §4], p. 12: for `p ≠ q`, (4.9)
`∫₀^∞ e^{−r²/2} r^{m+3} K̃_{2p}(½r²) K̃_{2q}(½r²) dr = 0` and (4.10)
`∫₀^∞ e^{−r²/2} r^{m+1} H̃_{2p}(½r²) H̃_{2q}(½r²) dr = 0`, `m = 2n`. -/
theorem lemma_4_1 {p q : ℕ} (hpq : p ≠ q) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ ((n + n) + 3) *
        ((kTildeReal n p).eval (r ^ 2 / 2) * (kTildeReal n q).eval (r ^ 2 / 2)) = 0 ∧
      ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ ((n + n) + 1) *
        ((hTildeReal n p).eval (r ^ 2 / 2) * (hTildeReal n q).eval (r ^ 2 / 2)) = 0 := by
  rw [← two_mul]
  exact ⟨integral_kTildeReal_mul n hpq, integral_hTildeReal_mul n hpq⟩

/-- **Lemma 4.2** [BDeSDeSS07, §4], p. 12: (i) `H̃_{2p}` is orthogonal to the radial `H_{2q+2}`
for `p ≤ q`; (ii) `r²K̃_{2p}` is for `p < q`. -/
theorem lemma_4_2 (p q : ℕ) :
    (p ≤ q → gaussPair (hTildeFun n p)
      ((((𝒮).gaussShift.dirac) ^ (2 * q + 2)) (smoothOneC (n + n))) = 0) ∧
    (p < q → gaussPair ((𝒮).hNormSq (kTildeFun n p))
      ((((𝒮).gaussShift.dirac) ^ (2 * q + 2)) (smoothOneC (n + n))) = 0) :=
  CliffordAnalysis.lemma_4_2 p q

/-- **Corollary 4.3** [BDeSDeSS07, §4], p. 12: for `p < q`, `r²K̃_{2p}` is orthogonal to `H̃_{2q}`,
`H_{2q+2}^{(3)}` and `H_{2q+2}^{(4)}`. -/
theorem corollary_4_3 {p q : ℕ} (h : p < q) :
    gaussPair ((𝒮).hNormSq (kTildeFun n p)) (hTildeFun n q) = 0 ∧
    gaussPair ((𝒮).hNormSq (kTildeFun n p)) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair ((𝒮).hNormSq (kTildeFun n p)) (hCliffordHermiteEven₂ n q) = 0 :=
  CliffordAnalysis.corollary_4_3 h

/-- **Corollary 4.4** [BDeSDeSS07, §4], p. 13: for `p < q`, `z†z K̃_{2p}` and `z z† K̃_{2p}` are
orthogonal to `z†z K̃_{2q}`, `z z† K̃_{2q}`, `H_{2q+2}^{(3)}` and `H_{2q+2}^{(4)}`. -/
theorem corollary_4_4 {p q : ℕ} (h : p < q) :
    (gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) ((𝒮).hzDagger ((𝒮).hz (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) ((𝒮).hz ((𝒮).hzDagger (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) (hCliffordHermiteEven₁ n q) = 0 ∧
      gaussPair ((𝒮).hzDagger ((𝒮).hz (kTildeFun n p))) (hCliffordHermiteEven₂ n q) = 0) ∧
    (gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) ((𝒮).hzDagger ((𝒮).hz (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) ((𝒮).hz ((𝒮).hzDagger (kTildeFun n q))) = 0 ∧
      gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) (hCliffordHermiteEven₁ n q) = 0 ∧
      gaussPair ((𝒮).hz ((𝒮).hzDagger (kTildeFun n p))) (hCliffordHermiteEven₂ n q) = 0) :=
  CliffordAnalysis.corollary_4_4 h

/-- **Proposition 4.5** [BDeSDeSS07, §4], p. 13: the odd types are orthogonal,
`∫ e^{−|z|²/2} (H_{2p+1}^{(i)})† H_{2q+1}^{(j)} dV = 0` for `i, j = 1, 2`, with `p ≠ q` when `i = j`. -/
theorem proposition_4_5 (p q : ℕ) :
    (p ≠ q → gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteOdd₁ n q) = 0 ∧
      gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteOdd₂ n q) = 0) ∧
    gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteOdd₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteOdd₁ n q) = 0 :=
  ⟨gaussPair_odd_same p q, gaussPair_odd_cross p q⟩

/-- **Proposition 4.6** [BDeSDeSS07, §4], p. 14, for `p ≠ q`: the even types of different degrees
are orthogonal, of the same type or not. -/
theorem proposition_4_6 {p q : ℕ} (hpq : p ≠ q) :
    gaussPair (hCliffordHermiteEven₁ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair (hCliffordHermiteEven₂ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteEven₁ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteEven₂ n p) (hCliffordHermiteEven₁ n q) = 0 :=
  gaussPair_even_ne p q hpq

/-- **Proposition 4.7** [BDeSDeSS07, §4], p. 16: odd and even types are orthogonal,
`∫ e^{−|z|²/2} (H_{2p+1}^{(i)})† H_{2q+2}^{(j)} dV = 0`, `i = 1, 2`, `j = 3, 4`. -/
theorem proposition_4_7 (p q : ℕ) :
    gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
    gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteEven₂ n q) = 0 :=
  gaussPair_odd_even p q

/-! §5: the Hermitean Clifford–Hermite functions -/

/-- **[BDeSDeSS07, §5], p. 16**: the Hermitean Clifford–Hermite functions
`Ψ_ℓ^{(i)}(z, z†) = e^{−|z|²/2} H_ℓ^{(i)}(√2z, √2z†)`. -/
theorem section_5_definition (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    hCliffordHermiteFunOdd₁ n p ξ = ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteOdd₁ n p ((√2 : ℝ) • ξ) ∧
    hCliffordHermiteFunOdd₂ n p ξ = ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteOdd₂ n p ((√2 : ℝ) • ξ) ∧
    hCliffordHermiteFunEven₁ n p ξ = ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteEven₁ n p ((√2 : ℝ) • ξ) ∧
    hCliffordHermiteFunEven₂ n p ξ = ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) • hCliffordHermiteEven₂ n p ((√2 : ℝ) • ξ) :=
  hCliffordHermiteFun_apply p ξ

/-- **[BDeSDeSS07, §5], p. 17**: the Rodrigues formulae
`Ψ_{2p+1}^{(1)} = 2^{−p−½} e^{|z|²/2} ∂_z†Δᵖ e^{−|z|²}`, `Ψ_{2p+1}^{(2)} = 2^{−p−½} e^{|z|²/2} ∂_zΔᵖ e^{−|z|²}`,
`Ψ_{2p+2}^{(3)} = 2^{−p−1} e^{|z|²/2} ∂_z∂_z†Δᵖ e^{−|z|²}`, `Ψ_{2p+2}^{(4)} = 2^{−p−1} e^{|z|²/2} ∂_z†∂_zΔᵖ e^{−|z|²}`,
stated as `D e^{−|z|²} = 2^{p+½} e^{−|z|²/2} Ψ`, `e^{−|z|²} = e^{−|z|²/2} e^{−|z|²/2}`. -/
theorem section_5_rodrigues (p : ℕ) :
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p)
        (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      ((√2 : ℂ) * 2 ^ p) • gaussianMulC _ (hCliffordHermiteFunOdd₁ n p) ∧
    ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      ((√2 : ℂ) * 2 ^ p) • gaussianMulC _ (hCliffordHermiteFunOdd₂ n p) ∧
    ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p)
        (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      (2 : ℂ) ^ (p + 1) • gaussianMulC _ (hCliffordHermiteFunEven₁ n p) ∧
    ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p)
        (gaussianMulC _ (gaussianMulC _ (smoothOneC (n + n)))) =
      (2 : ℂ) ^ (p + 1) • gaussianMulC _ (hCliffordHermiteFunEven₂ n p) :=
  hCliffordHermiteFun_rodrigues p

/-- **[BDeSDeSS07, §5], p. 17**: the creation relations, `(−½z† + ∂_z)Ψ_{2p+1}^{(1)} = √2Ψ_{2p+2}^{(3)}`,
`(−½z + ∂_z†)Ψ_{2p+1}^{(1)} = 0`, `(−½z† + ∂_z)Ψ_{2p+1}^{(2)} = 0`, `(−½z + ∂_z†)Ψ_{2p+1}^{(2)} = √2Ψ_{2p+2}^{(4)}`,
`(−½z† + ∂_z)Ψ^{(3)} = 0`, `(−½z + ∂_z†)Ψ_{2p+2}^{(3)} = (1/(2√2))Ψ_{2p+3}^{(1)}`,
`(−½z† + ∂_z)Ψ_{2p+2}^{(4)} = (1/(2√2))Ψ_{2p+3}^{(2)}`, `(−½z + ∂_z†)Ψ^{(4)} = 0`
(`−½z† + ∂_z`, `−½z + ∂_z†` are the Gaussian shifts of `∂_z`, `∂_z†`; the paper's index `2p` of the
even functions is `2p + 2` here). -/
theorem section_5_creation (p : ℕ) :
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunOdd₁ n p) = (√2 : ℂ) • hCliffordHermiteFunEven₁ n p ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunOdd₁ n p) = 0 ∧
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunOdd₂ n p) = 0 ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunOdd₂ n p) = (√2 : ℂ) • hCliffordHermiteFunEven₂ n p ∧
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunEven₁ n p) = 0 ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunEven₁ n p) = (1 / (2 * √2) : ℂ) • hCliffordHermiteFunOdd₁ n (p + 1) ∧
    (𝒮).gaussShift.hDirac (hCliffordHermiteFunEven₂ n p) = (1 / (2 * √2) : ℂ) • hCliffordHermiteFunOdd₂ n (p + 1) ∧
    (𝒮).gaussShift.hDiracDagger (hCliffordHermiteFunEven₂ n p) = 0 :=
  hCliffordHermiteFun_creation p

/-- **[BDeSDeSS07, §5], p. 18**: the annihilation relations,
`(½z† + ∂_z)Ψ_{2p+1}^{(1)} = −2√2(p + β)Ψ_{2p}^{(3)} − 2√2 βΨ_{2p}^{(4)}` (here `p + 1` for `p`),
`(½z + ∂_z†)Ψ_{2p+1}^{(1)} = 0`, `(½z† + ∂_z)Ψ_{2p+1}^{(2)} = 0`,
`(½z + ∂_z†)Ψ_{2p+1}^{(2)} = 2√2(β − n)Ψ_{2p}^{(3)} + 2√2(β − p − n)Ψ_{2p}^{(4)}` (here `p + 1` for `p`),
`(½z† + ∂_z)Ψ_{2p+2}^{(3)} = (1/√2)Ψ_{2p+1}^{(2)}β`,
`(½z + ∂_z†)Ψ_{2p+2}^{(3)} = −(1/√2)Ψ_{2p+1}^{(1)}(n + p − β + 1)`,
`(½z† + ∂_z)Ψ_{2p+2}^{(4)} = −(1/√2)Ψ_{2p+1}^{(2)}(β + p + 1)`,
`(½z + ∂_z†)Ψ_{2p+2}^{(4)} = (1/√2)Ψ_{2p+1}^{(1)}(n − β)`; `β` on the left of the even functions is
`spinEuler`, on the right of the odd ones right multiplication by `β` (`smoothRightBeta`). -/
theorem section_5_annihilation (p : ℕ) :
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunOdd₁ n (p + 1)) =
        (-2 * √2 : ℂ) • (((p : ℂ) + 1) • hCliffordHermiteFunEven₁ n p + (𝒮).spinEuler (hCliffordHermiteFunEven₁ n p)) +
        (-2 * √2 : ℂ) • (𝒮).spinEuler (hCliffordHermiteFunEven₂ n p) ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunOdd₁ n p) = 0 ∧
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunOdd₂ n p) = 0 ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunOdd₂ n (p + 1)) =
        (2 * √2 : ℂ) • ((𝒮).spinEuler (hCliffordHermiteFunEven₁ n p) - (n : ℂ) • hCliffordHermiteFunEven₁ n p) +
        (2 * √2 : ℂ) • ((𝒮).spinEuler (hCliffordHermiteFunEven₂ n p) - ((p : ℂ) + 1 + n) • hCliffordHermiteFunEven₂ n p) ∧
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunEven₁ n p) = (1 / √2 : ℂ) • smoothRightBeta n (hCliffordHermiteFunOdd₂ n p) ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunEven₁ n p) =
        (-(1 / √2) : ℂ) • (((n : ℂ) + p + 1) • hCliffordHermiteFunOdd₁ n p - smoothRightBeta n (hCliffordHermiteFunOdd₁ n p)) ∧
    ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger) (hCliffordHermiteFunEven₂ n p) =
        (-(1 / √2) : ℂ) • (smoothRightBeta n (hCliffordHermiteFunOdd₂ n p) + ((p : ℂ) + 1) • hCliffordHermiteFunOdd₂ n p) ∧
    ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz) (hCliffordHermiteFunEven₂ n p) = (1 / √2 : ℂ) • ((n : ℂ) • hCliffordHermiteFunOdd₁ n p - smoothRightBeta n (hCliffordHermiteFunOdd₁ n p)) :=
  hCliffordHermiteFun_annihilation p

/-- **[BDeSDeSS07, §5], p. 17**: the matrix creation operators (`opMatApply`, operator matrices
acting on matrices of functions), for HCHF I–II and III–IV. -/
theorem section_5_matrix_creation (p : ℕ) :
    opMatApply (!![(𝒮).gaussShift.hDiracDagger, (𝒮).gaussShift.hDirac; (𝒮).gaussShift.hDirac, (𝒮).gaussShift.hDiracDagger] * !![(𝒮).gaussShift.hDirac, (𝒮).gaussShift.hDiracDagger; (𝒮).gaussShift.hDiracDagger, (𝒮).gaussShift.hDirac])
        !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p; hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] =
      (1 / 2 : ℂ) • !![hCliffordHermiteFunOdd₁ n (p + 1), hCliffordHermiteFunOdd₂ n (p + 1); hCliffordHermiteFunOdd₂ n (p + 1), hCliffordHermiteFunOdd₁ n (p + 1)] ∧
    opMatApply (!![(𝒮).gaussShift.hDirac, (𝒮).gaussShift.hDiracDagger; (𝒮).gaussShift.hDiracDagger, (𝒮).gaussShift.hDirac] * !![(𝒮).gaussShift.hDiracDagger, (𝒮).gaussShift.hDirac; (𝒮).gaussShift.hDirac, (𝒮).gaussShift.hDiracDagger])
        !![hCliffordHermiteFunEven₂ n p, hCliffordHermiteFunEven₁ n p; hCliffordHermiteFunEven₁ n p, hCliffordHermiteFunEven₂ n p] =
      (1 / 2 : ℂ) • !![hCliffordHermiteFunEven₂ n (p + 1), hCliffordHermiteFunEven₁ n (p + 1); hCliffordHermiteFunEven₁ n (p + 1), hCliffordHermiteFunEven₂ n (p + 1)] :=
  hCliffordHermiteFun_matrix_creation p

/-- **[BDeSDeSS07, §5], p. 18**: the matrix annihilation operators, `2(p + 1)(p + n + 1)` for HCHF I–II
and `2(p + 1)(p + n)` for III–IV (here `Ψ_{2p+4} → Ψ_{2p+2}`, the factor `2(p + 2)(p + 1 + n)`). -/
theorem section_5_matrix_annihilation (p : ℕ) :
    opMatApply (!![((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz), ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger); ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger), ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz)] * !![((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger), ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz); ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz), ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger)])
        !![hCliffordHermiteFunOdd₁ n (p + 1), hCliffordHermiteFunOdd₂ n (p + 1); hCliffordHermiteFunOdd₂ n (p + 1), hCliffordHermiteFunOdd₁ n (p + 1)] =
      (2 * ((p : ℂ) + 1) * ((p : ℂ) + n + 1)) • !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p; hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] ∧
    opMatApply (!![((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger), ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz); ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz), ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger)] * !![((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz), ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger); ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger), ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz)])
        !![hCliffordHermiteFunEven₁ n (p + 1) + hCliffordHermiteFunEven₂ n (p + 1), 0; 0, hCliffordHermiteFunEven₁ n (p + 1) + hCliffordHermiteFunEven₂ n (p + 1)] =
      (2 * ((p : ℂ) + 2) * ((p : ℂ) + 1 + n)) • !![hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p, 0; 0, hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p] :=
  hCliffordHermiteFun_matrix_annihilation p

/-- **[BDeSDeSS07, §5], p. 19**: the eigenvalue relations, eigenvalue `−(p + 1)` for HCHF I–II and
`−(p + n)` for the diagonal matrix of `Ψ_{2p}^{(3)} + Ψ_{2p}^{(4)}` (here `Ψ_{2p+2}`, `−(p + 1 + n)`). -/
theorem section_5_eigen (p : ℕ) :
    opMatApply (!![((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz), ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger); ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger), ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz)] * !![(𝒮).gaussShift.hDirac, (𝒮).gaussShift.hDiracDagger; (𝒮).gaussShift.hDiracDagger, (𝒮).gaussShift.hDirac])
        !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p; hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] =
      (-((p : ℂ) + 1)) • !![hCliffordHermiteFunOdd₁ n p, hCliffordHermiteFunOdd₂ n p; hCliffordHermiteFunOdd₂ n p, hCliffordHermiteFunOdd₁ n p] ∧
    opMatApply (!![((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger), ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz); ((𝒮).hDiracDagger + (1 / 2 : ℂ) • (𝒮).hz), ((𝒮).hDirac + (1 / 2 : ℂ) • (𝒮).hzDagger)] * !![(𝒮).gaussShift.hDiracDagger, (𝒮).gaussShift.hDirac; (𝒮).gaussShift.hDirac, (𝒮).gaussShift.hDiracDagger])
        !![hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p, 0; 0, hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p] =
      (-((p : ℂ) + 1 + n)) • !![hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p, 0; 0, hCliffordHermiteFunEven₁ n p + hCliffordHermiteFunEven₂ n p] :=
  hCliffordHermiteFun_matrix_eigen p

/-! §6 -/

/-- **[BDeSDeSS07, §6], p. 19**: the mother wavelets `ψ_ℓ = D_ℓ e^{−|z|²/2} = e^{−|z|²/2} H_ℓ`. -/
theorem section_6_mother_wavelets (p : ℕ) :
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₁ n p) ∧
    ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₂ n p) ∧
    ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₁ n p) ∧
    ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₂ n p) :=
  hCliffordHermite_rodrigues p

/-! Errata -/

/-- **[BDeSDeSS07, Proposition 4.6], p. 14, as printed, is false** for `n ≥ 2`: the even types of
different type and the same degree are not orthogonal, `⟨H_2^{(3)}, H_2^{(4)}⟩ = −¼(2π)ⁿ[(n − β)β]† ≠ 0`
(the same claim as the second display of p. 11 for `k = l`). -/
theorem proposition_4_6_printed (hn : 2 ≤ n) :
    ¬ ∀ p q : ℕ, ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul
      (cliffordDagger (n + n) (hCliffordHermiteEven₁ n p ξ)) (hCliffordHermiteEven₂ n q ξ) = 0 :=
  fun h => gaussPair_even₁_zero_even₂_zero_ne_zero hn (h 0 0)

end CliffordAnalysis.BDeSDeSS07
