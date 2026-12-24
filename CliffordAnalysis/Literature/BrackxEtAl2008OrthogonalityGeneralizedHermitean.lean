/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.GeneralizedCliffordHermiteOrthogonality

/-!
# [BDeSDeSES08]: Orthogonality of the generalized Hermitean Clifford–Hermite polynomials

F. Brackx, H. De Schepper, N. De Schepper, D. Eelbode and F. Sommen, "Orthogonality of the generalized Hermitean
Clifford–Hermite polynomials," *Integral Transforms Spec. Funct.* **19** (2008), 687–707,
DOI 10.1080/10652460802166799. Read in full on the authors' preprint of 2007-12-27 (21 pp., the journal's
template); the docstrings give its pages.

The setting is that of [BDeSDeSS09] (`Literature/BrackxEtAl2009GeneralizedHermiteanCliffordHermite.lean`): the
Witt basis, `z`, `z†`, `∂_z`, `∂_z†`, `β`, `E_z`, `E_{z†}` of the Dirac–Weyl system `smoothDiracWeylC (n + n)` of the
smooth `ℂ_{2n}`-valued functions on `ℝ^{2n}`, `X| = J[X]` (`twistedPos`); the four types `H_{s,k,ℓ}` as the
multiplication operators `ghcOdd₁ k ℓ p`, `ghcOdd₂`, `ghcEven₁`, `ghcEven₂`, the polynomials their values on `1`
(`ghcPoly₁ n k ℓ p`, …); `H̃_{2p,k+ℓ}(r) = 2ᵖp!L_p^{n+k+ℓ}(½r²)` and `K_{2p,k+ℓ}(r) = (−1)ᵖ2^{p−2}p!L_p^{n+k+ℓ+1}(½r²)`
(`hTildePoly`, `kTildePoly` as polynomials in `½|z|²`, `hTildeReal`, `kTildeReal` in `u = ½r²`); the Euclidean
`H_{2q,k+ℓ}(X)` is `gchpEven (n + k + ℓ) q`. The weighted pairing `∫ e^{−|z|²/2} f†g dV` is `gaussPair f g`, the
sphere pairing `∫_{S^{2n−1}} f(ω)†g(ω) dσ` is `spherePair f g`; on `S^{2n−1}`, `Ξ = Z/|Z|` is `z`.

Where the formal statement departs from the paper:

* a Hermitean inner spherical monogenic `P_{k,ℓ}` is an `h`-spherical monogenic of degree `(k, ℓ)`
  (`IsHSphericalMonogenic`) that is a polynomial (`IsPoly`), with values in `ℂ_{2n}`; Lemma 4.6, Propositions 4.7 and
  4.8, stated in the paper for spinor-valued `P`, are proved for `ℂ_{2n}`-valued ones; the paper's dimension is
  `2n ≥ 2` (`0 < n`);
* the paper proves Lemma 4.6 on the homogeneous spinor spaces `𝕊ⱼ` through the action of `J` on `𝕊ⱼ`, (6)–(15); the
  library proves it from Gaussian integration by parts, `⟨F, z†zQ⟩ = 2⟨F, (β + k′)Q⟩` for `∂_z†F = 0`
  (`gaussPair_hzDagger_hz_eq`), and the Gaussian moments, which is also how (12) is proved; (6), (7), (8), (11),
  (12), (14), (15) are stated, the `𝕊ⱼ`-valued `Q` read as `βQ = jQ`; in (9), (10), (13), which carry the action of
  `J` on `𝕊ⱼ` and on the sphere integrals, `P` and `P̃` with values in `𝕊ⱼ` are read as `J[P] = iʲP`, `J[P̃] = iʲP̃`
  (`J` acting pointwise, `smoothJ`), with `βP̃ = jP̃` in (13), and `J` acts on the `ℂ_{2n}`-valued sphere integral
  through the coefficient vectors (`coordJ`);
* Lemma 4.3 is stated for homogeneous polynomials `P`, `Q` of degree `k + ℓ` (the paper's inner spherical
  monogenics among them): only the homogeneity is used; `r²K_{2p}P` is `|z|²K_{2p}P`;
* (11), the Fischer decomposition `J[X]P̃ = P′ + XP*`: `P*` and `P′ = J[X]P̃ − XP*` are given explicitly and shown
  monogenic (their degrees are those of `P̃`, `J[X]P̃`);
* (16) is stated for the type-three pair, as in the paper, with the factor `(−1)^{p+1}/2` taken out of both terms;
  (17) is `ClassicalAnalysis.integral_hTildeReal_mul_kTildeReal_eq`, with `n + k + ℓ = M + 1`;
* Corollary 4.4 is stated in the printed form `∫_{ℝ^{2n}} e^{−r²/2} r^{2k+2ℓ+2}K_{2p}H̃_{2q} dV = 0` (the factor
  `1/a_{2n}` dropped) and in its radial form.

This file is [BDeSDeSES08]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem MeasureTheory Polynomial Set

namespace CliffordAnalysis.BDeSDeSES08

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

/-! §2: the Hermitean Clifford setting (recall) -/

/-- **[BDeSDeSES08, §2], pp. 3–4**: the Witt basis, `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ† = 0`, `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`, and
`X = z − z†`, `∂_X = 2(∂_z† − ∂_z)`. -/
theorem section_2_witt (j k : Fin n) :
    (𝒮).witt j * (𝒮).witt k + (𝒮).witt k * (𝒮).witt j = 0 ∧
      (𝒮).wittDagger j * (𝒮).wittDagger k + (𝒮).wittDagger k * (𝒮).wittDagger j = 0 ∧
      (𝒮).witt j * (𝒮).wittDagger k + (𝒮).wittDagger k * (𝒮).witt j = (if j = k then 1 else 0) ∧
      (𝒮).pos = (𝒮).hz - (𝒮).hzDagger ∧ (𝒮).dirac = (2 : ℂ) • ((𝒮).hDiracDagger - (𝒮).hDirac) :=
  ⟨(𝒮).witt_anticomm j k, (𝒮).wittDagger_anticomm j k, (𝒮).witt_mul_wittDagger_add j k, (𝒮).pos_eq,
    (𝒮).dirac_eq⟩

/-! §3: the generalized Hermitean Clifford–Hermite polynomials (recall) -/

/-- **[BDeSDeSES08, §3], p. 5**: the generalized Clifford–Hermite polynomials of `ℝ^{2n}` are orthogonal,
`∫ e^{−|X|²/2}(H_{s,k}P_k)†H_{t,k′}P_{k′} dV = 0` for `(s, k) ≠ (t, k′)`. -/
theorem section_3_gchp_orthogonality {k k' : ℕ} {P Q : CliffordPolynomial (n + n)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + n) k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule (n + n) k') (hQm : PolynomialMonogenic Q) {s t : ℕ}
    (h : s ≠ t ∨ k ≠ k') :
    cliffordIntegral (fun x => Real.exp (-euclideanNormSq x / 2) •
      (cliffordConj (cliffordHermiteRadial (n + n) k s x * cliffordPolynomialRealize (n + n) P x) *
        (cliffordHermiteRadial (n + n) k' t x * cliffordPolynomialRealize (n + n) Q x))) = 0 :=
  cliffordIntegral_exp_cliffordConj_cliffordHermiteRadial_mul_eq_zero hP hPm hQ hQm h

/-- **(1)** [BDeSDeSES08, §3], p. 5, with the four types of p. 6: `D_s(∂_z, ∂_z†)(e^{−|z|²/2}P_{k,ℓ}) =
H_{s,k,ℓ}e^{−|z|²/2}P_{k,ℓ}`, `D_{2p+1}^{(1)} = ∂_z†Δᵖ`, `D_{2p+1}^{(2)} = ∂_zΔᵖ`, `D_{2p+2}^{(3)} = ∂_z∂_z†Δᵖ`,
`D_{2p+2}^{(4)} = ∂_z†∂_zΔᵖ`, with `∂_z² = 0 = (∂_z†)²` and `Δ = 4(∂_z∂_z† + ∂_z†∂_z)`. -/
theorem equation_1 {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (p : ℕ) :
    (((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC (n + n) P) = gaussianMulC (n + n) ((𝒮).ghcOdd₁ k ℓ p P) ∧
      ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC (n + n) P) = gaussianMulC (n + n) ((𝒮).ghcOdd₂ k ℓ p P) ∧
      ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC (n + n) P) =
        gaussianMulC (n + n) ((𝒮).ghcEven₁ k ℓ p P) ∧
      ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC (n + n) P) =
        gaussianMulC (n + n) ((𝒮).ghcEven₂ k ℓ p P)) ∧
    (𝒮).hDirac * (𝒮).hDirac = 0 ∧ (𝒮).hDiracDagger * (𝒮).hDiracDagger = 0 ∧
      (𝒮).laplacian = (4 : ℂ) • ((𝒮).hDirac * (𝒮).hDiracDagger + (𝒮).hDiracDagger * (𝒮).hDirac) :=
  ⟨ghc_rodrigues_gaussian hP p, (𝒮).hDirac_mul_hDirac, (𝒮).hDiracDagger_mul_hDiracDagger, (𝒮).laplacian_eq⟩

/-- **[BDeSDeSES08, §3], p. 6, and (2), (3)**: `H_{2p+1,k,ℓ}^{(1)} = (−1)^{p+1}/2 z H̃_{2p,k+ℓ}`,
`H_{2p+1,k,ℓ}^{(2)} = (−1)^{p+1}/2 z† H̃_{2p,k+ℓ}`, `H_{2p+2,k,ℓ}^{(3)} = z†z K_{2p,k+ℓ} + (−1)^{p+1}/2 (β + k)H̃_{2p,k+ℓ}`,
`H_{2p+2,k,ℓ}^{(4)} = z z† K_{2p,k+ℓ} + (−1)^{p+1}/2 (n − β + ℓ)H̃_{2p,k+ℓ}`, `H̃_{2p,k+ℓ} = 2ᵖp!L_p^{n+k+ℓ}`,
`K_{2p,k+ℓ} = (−1)ᵖ2^{p−2}p!L_p^{n+k+ℓ+1}`. -/
theorem section_3_types (k ℓ p : ℕ) :
    (𝒮).ghcOdd₁ k ℓ p = ((-1 : ℂ) ^ p * (-1 / 2)) • ((𝒮).hz * (𝒮).radOp (hTildePoly (n + k + ℓ) p)) ∧
    (𝒮).ghcOdd₂ k ℓ p = ((-1 : ℂ) ^ p * (-1 / 2)) • ((𝒮).hzDagger * (𝒮).radOp (hTildePoly (n + k + ℓ) p)) ∧
    (𝒮).ghcEven₁ k ℓ p = (𝒮).hzDagger * (𝒮).hz * (𝒮).radOp (kTildePoly (n + k + ℓ) p) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        (𝒮).radOp (hTildePoly (n + k + ℓ) p)) ∧
    (𝒮).ghcEven₂ k ℓ p = (𝒮).hz * (𝒮).hzDagger * (𝒮).radOp (kTildePoly (n + k + ℓ) p) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).radOp (hTildePoly (n + k + ℓ) p)) ∧
    hTildePoly (n + k + ℓ) p = C ((2 : ℂ) ^ p * p.factorial) * lagC (n + k + ℓ : ℕ) p ∧
    kTildePoly (n + k + ℓ) p = C ((-1 : ℂ) ^ p * 2 ^ p * p.factorial / 4) * lagC ((n + k + ℓ : ℕ) + 1) p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[BDeSDeSES08, §3], pp. 6**: `(H_{2p+1,k,ℓ}^{(1)})† = H_{2p+1,k,ℓ}^{(2)}`, `(H_{2p+2,k,ℓ}^{(3)})† = H_{2p+2,k,ℓ}^{(3)}`,
`(H_{2p+2,k,ℓ}^{(4)})† = H_{2p+2,k,ℓ}^{(4)}`. -/
theorem section_3_adjoint (k ℓ p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (ghcPoly₁ n k ℓ p ξ) = ghcPoly₂ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₃ n k ℓ p ξ) = ghcPoly₃ n k ℓ p ξ ∧
    cliffordDagger (n + n) (ghcPoly₄ n k ℓ p ξ) = ghcPoly₄ n k ℓ p ξ :=
  ⟨(cliffordDagger_ghcPoly_odd k ℓ p ξ).1, (cliffordDagger_ghcPoly_even k ℓ p ξ).1,
    (cliffordDagger_ghcPoly_even k ℓ p ξ).2⟩

/-! §4.1: the odd degrees -/

/-- **(4)** [BDeSDeSES08, §4.1], p. 7: `∫₀^∞ e^{−u}u^α L_p^α(u)L_q^α(u) du = 0`, `p ≠ q`, `α > −1`. -/
theorem equation_4 {α : ℝ} (hα : -1 < α) {p q : ℕ} (h : p ≠ q) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ α * (generalizedLaguerre α p).eval u *
      (generalizedLaguerre α q).eval u = 0 := by
  rw [integral_laguerre_mul_laguerre hα p q, ite_eq_right h]

/-- **Lemma 4.1** [BDeSDeSES08, §4.1], p. 7: for `p ≠ q`, (i) `∫₀^∞ e^{−r²/2}r^{2n+2k+2ℓ+3}K_{2p,k+ℓ}K_{2q,k+ℓ} dr = 0`,
(ii) `∫₀^∞ e^{−r²/2}r^{2n+2k+2ℓ+1}H̃_{2p,k+ℓ}H̃_{2q,k+ℓ} dr = 0`. -/
theorem lemma_4_1 (k ℓ : ℕ) {p q : ℕ} (h : p ≠ q) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * (n + k + ℓ) + 3) *
        ((kTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (kTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) = 0 ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * (n + k + ℓ) + 1) *
        ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) = 0 :=
  ⟨integral_kTildeReal_mul _ h, integral_hTildeReal_mul _ h⟩

/-- **Proposition 4.2** [BDeSDeSES08, §4.1], pp. 7–8: for Hermitean inner spherical monogenics `P_{k,ℓ}`, `P̃_{k′,ℓ′}`
with `k + ℓ = k′ + ℓ′`, `∫ e^{−|z|²/2}(H_{2p+1,k,ℓ}^{(i)}P)†H_{2q+1,k′,ℓ′}^{(j)}P̃ dV = 0` for `i ≠ j`, and for `i = j`,
`p ≠ q`. -/
theorem proposition_4_2 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') (p q : ℕ) :
    gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcOdd₂ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcOdd₁ k' ℓ' q Q) = 0 ∧
    (p ≠ q → gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcOdd₁ k' ℓ' q Q) = 0) ∧
    (p ≠ q → gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcOdd₂ k' ℓ' q Q) = 0) :=
  gaussPair_ghcOdd_eq_zero hn hP hPp hQ hQp h p q

/-! §4.2: the even degrees -/

/-- **Lemma 4.3** [BDeSDeSES08, §4.2], pp. 8–9: (i) `H̃_{2p,k+ℓ}(r)P_{k+ℓ}` is orthogonal to `H_{2q+2,k+ℓ}(X)P̃_{k+ℓ}` for
`p ≤ q`, (ii) `r²K_{2p,k+ℓ}(r)P_{k+ℓ}` for `p < q`. -/
theorem lemma_4_3 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ : ℕ}
    (hP : (𝒮).euler P = ((k + ℓ : ℕ) : ℂ) • P) (hPp : IsPoly P) (hQ : (𝒮).euler Q = ((k + ℓ : ℕ) : ℂ) • Q)
    (hQp : IsPoly Q) {p q : ℕ} :
    (p ≤ q → gaussPair ((𝒮).radOp (hTildePoly (n + (k + ℓ)) p) P) ((𝒮).gchpEven (n + (k + ℓ)) (q + 1) Q) = 0) ∧
    (p < q → gaussPair ((𝒮).hNormSq ((𝒮).radOp (kTildePoly (n + (k + ℓ)) p) P))
      ((𝒮).gchpEven (n + (k + ℓ)) (q + 1) Q) = 0) :=
  gaussPair_radOp_gchpEven_eq_zero hn hP hPp hQ hQp

/-- **Corollary 4.4** [BDeSDeSES08, §4.2], p. 9: `∫_{ℝ^{2n}} e^{−r²/2}r^{2k+2ℓ+2}K_{2p,k+ℓ}(r)H̃_{2q,k+ℓ}(r) dV = 0` for
`p < q`, and radially `∫₀^∞ e^{−r²/2}r^{2n+1+2k+2ℓ}K_{2p,k+ℓ}H̃_{2q,k+ℓ} dr = 0`. -/
theorem corollary_4_4 (hn : 0 < n) (k ℓ : ℕ) {p q : ℕ} (h : p < q) :
    ∫ x : EuclideanSpace ℝ (Fin (n + n)), Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (2 * k + 2 * ℓ + 2) *
        ((kTildeReal (n + k + ℓ) p).eval (‖x‖ ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (‖x‖ ^ 2 / 2)) = 0 ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * (n + k + ℓ) + 1) *
        ((kTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) = 0 :=
  ⟨integral_norm_kTildeReal_mul_hTildeReal hn k ℓ h, integral_kTildeReal_mul_hTildeReal _ h⟩

/-- **(5)** [BDeSDeSES08, §4.2], p. 9: `H_{2q+2,k+ℓ}(X) = 4(−1)^{q+1}(H_{2q+2,k,ℓ}^{(3)} + H_{2q+2,k,ℓ}^{(4)}) =
4(−1)^{q+1}(|z|²K_{2q,k+ℓ} + (−1)^{q+1}/2 (n + k + ℓ)H̃_{2q,k+ℓ})`, and in the variable `u = ½r²`,
`(−1)^{q+1}/4 H_{2q+2,k+ℓ} = 2uK_{2q,k+ℓ} + (−1)^{q+1}/2 (n + k + ℓ)H̃_{2q,k+ℓ}`. -/
theorem equation_5 (k ℓ q : ℕ) :
    ((𝒮).gchpEven (n + k + ℓ) (q + 1) (smoothOneC (n + n)) =
        (4 * (-1 : ℂ) ^ (q + 1)) • (ghcPoly₃ n k ℓ q + ghcPoly₄ n k ℓ q) ∧
      ghcPoly₃ n k ℓ q + ghcPoly₄ n k ℓ q = (𝒮).hNormSq ((𝒮).radOp (kTildePoly (n + k + ℓ) q) (smoothOneC (n + n))) +
        ((-1 : ℂ) ^ (q + 1) / 2 * (n + k + ℓ : ℕ)) • (𝒮).radOp (hTildePoly (n + k + ℓ) q) (smoothOneC (n + n))) ∧
    C ((-1 : ℝ) ^ (q + 1) / 4) * gchpReal (n + k + ℓ) (q + 1) =
      C 2 * X * kTildeReal (n + k + ℓ) q + C ((-1 : ℝ) ^ (q + 1) / 2 * (n + k + ℓ : ℕ)) * hTildeReal (n + k + ℓ) q :=
  ⟨ghcPoly_even_add_eq_gchpEven k ℓ q, gchpReal_succ_eq _ q⟩

/-- **Corollary 4.5** [BDeSDeSES08, §4.2], pp. 9–11: for `p < q`, `z†zK_{2p,k+ℓ}P_{k,ℓ}` and `zz†K_{2p,k+ℓ}P_{k,ℓ}`
are orthogonal to (i) `z†zK_{2q,k+ℓ}P̃_{k′,ℓ′}`, (ii) `zz†K_{2q,k+ℓ}P̃_{k′,ℓ′}`, (iii) `H_{2q+2,k′,ℓ′}^{(3)}P̃_{k′,ℓ′}`,
(iv) `H_{2q+2,k′,ℓ′}^{(4)}P̃_{k′,ℓ′}`, `k + ℓ = k′ + ℓ′`. -/
theorem corollary_4_5 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {p q : ℕ} (hpq : p < q) :
    ∀ A ∈ ({(𝒮).hzDagger * (𝒮).hz, (𝒮).hz * (𝒮).hzDagger} : Set (Module.End ℂ (cliffordSmoothFun (n + n)))),
      gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P)
          (((𝒮).hzDagger * (𝒮).hz * (𝒮).radOp (kTildePoly (n + k + ℓ) q)) Q) = 0 ∧
        gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P)
          (((𝒮).hz * (𝒮).hzDagger * (𝒮).radOp (kTildePoly (n + k + ℓ) q)) Q) = 0 ∧
        gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
        gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 :=
  gaussPair_kTilde_even_eq_zero hn hP hPp hQ hQp h hpq

/-- **Lemma 4.6** [BDeSDeSES08, §4.2], p. 11: for Hermitean inner spherical monogenics `P_{k,ℓ}`, `P̃_{k′,ℓ′}`,
`k + ℓ = k′ + ℓ′`: (i) `∫P†(β + k)(β + k′)P̃ dS = (n + k + ℓ)∫P†(β + k)Ξ†ΞP̃ dS`, (ii) `∫P†(n − β + ℓ)(n − β + ℓ′)P̃ dS =
(n + k + ℓ)∫P†(n − β + ℓ)ΞΞ†P̃ dS`, (iii) `∫P†(β + k)(n − β + ℓ′)P̃ dS = (n + k + ℓ)∫P†(β + k)ΞΞ†P̃ dS`,
(iv) `∫P†(n − β + ℓ)(β + k′)P̃ dS = (n + k + ℓ)∫P†(n − β + ℓ)Ξ†ΞP̃ dS`. -/
theorem lemma_4_6 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') :
    spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      ((n + k + ℓ : ℕ) : ℂ) • spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        (𝒮).hzDagger * (𝒮).hz) Q) ∧
    spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) * ((n : Module.End ℂ (cliffordSmoothFun (n + n))) -
          (𝒮).spinEuler + (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      ((n + k + ℓ : ℕ) : ℂ) • spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hz * (𝒮).hzDagger) Q) ∧
    spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
          (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      ((n + k + ℓ : ℕ) : ℂ) • spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        (𝒮).hz * (𝒮).hzDagger) Q) ∧
    spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) *
          ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      ((n + k + ℓ : ℕ) : ℂ) • spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hzDagger * (𝒮).hz) Q) :=
  sphere_lemma_4_6 hn hP hPp hQ hQp h

/-- **(6), (7), (8)** [BDeSDeSES08, §4.2], p. 12: `Ξ = ½(1 + iJ)[ω]`, `Ξ† = −½(1 − iJ)[ω]`, i.e. `z = ½(X + iX|)`,
`z† = −½(X − iX|)`, and `Ξ†Ξ = −¼(ω − iJ[ω])(ω + iJ[ω])`, which is `½ − (i/4)ωJ[ω] + (i/4)J[ω]ω` on the unit sphere,
`|z|² = 1`. -/
theorem equation_6_7_8 :
    ((𝒮).hz = (1 / 2 : ℂ) • ((𝒮).pos + Complex.I • (𝒮).twistedPos) ∧
      (𝒮).hzDagger = (-1 / 2 : ℂ) • ((𝒮).pos - Complex.I • (𝒮).twistedPos)) ∧
    ((𝒮).hzDagger * (𝒮).hz =
        (-1 / 4 : ℂ) • (((𝒮).pos - Complex.I • (𝒮).twistedPos) * ((𝒮).pos + Complex.I • (𝒮).twistedPos)) ∧
      (𝒮).hzDagger * (𝒮).hz = (1 / 2 : ℂ) • (𝒮).hNormSq - (Complex.I / 4) • ((𝒮).pos * (𝒮).twistedPos) +
        (Complex.I / 4) • ((𝒮).twistedPos * (𝒮).pos)) :=
  ⟨(𝒮).hz_eq_pos_twistedPos, (𝒮).hzDagger_mul_hz_eq⟩

/-- **(9)** [BDeSDeSES08, §4.2], p. 13: for `P`, `P̃` with values in `𝕊ⱼ` (`J[P] = iʲP`, `J[P̃] = iʲP̃`),
`J[∫P(ω)†ωJ[ω]P̃(ω) dS] = −∫P(ω)†J[ω]ωP̃(ω) dS`. -/
theorem equation_9 {P Q : cliffordSmoothFun (n + n)} {j : ℕ} (hJP : smoothJ n P = Complex.I ^ j • P)
    (hJQ : smoothJ n Q = Complex.I ^ j • Q) :
    coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q))) = -spherePair P ((𝒮).twistedPos ((𝒮).pos Q)) :=
  coordJ_spherePair_pos_twistedPos hJP hJQ

/-- **(10)** [BDeSDeSES08, §4.2], p. 13: (8) rewritten with (9), for `P`, `P̃` with values in `𝕊ⱼ`,
`∫P†Ξ†ΞP̃ dS = ½∫P†P̃ dS − (i/4)(∫P†ωJ[ω]P̃ dS + J[∫P†ωJ[ω]P̃ dS])`. -/
theorem equation_10 {P Q : cliffordSmoothFun (n + n)} {j : ℕ} (hJP : smoothJ n P = Complex.I ^ j • P)
    (hJQ : smoothJ n Q = Complex.I ^ j • Q) :
    spherePair P (((𝒮).hzDagger * (𝒮).hz) Q) = (1 / 2 : ℂ) • spherePair P Q -
      (Complex.I / 4) • (spherePair P ((𝒮).pos ((𝒮).twistedPos Q)) +
        coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q)))) :=
  spherePair_hzDagger_hz_eq hJP hJQ

/-- **(11)** [BDeSDeSES08, §4.2], p. 14: `{∂_X, J[X]} = −2i(n − 2β + E_{z†} − E_z)`, and for `P̃_{k′,ℓ′}` with values
in `𝕊ⱼ`, `P* = −∂_X[J[X]P̃]/(2(k′ + ℓ′ + n)) = i(n − 2j + ℓ′ − k′)/(k′ + ℓ′ + n) P̃` and `J[X]P̃ = P′ + XP*` with `P′`,
`P*` monogenic. -/
theorem equation_11 (hn : 0 < n) {Q : cliffordSmoothFun (n + n)} {k' ℓ' : ℕ}
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') {j : ℕ} (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) :
    (𝒮).dirac * (𝒮).twistedPos + (𝒮).twistedPos * (𝒮).dirac =
      (-2 * Complex.I) • ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler - (𝒮).spinEuler +
        (𝒮).hEulerDagger - (𝒮).hEuler) ∧
    ((𝒮).dirac ((𝒮).twistedPos Q) = (-2 * Complex.I * ((n : ℂ) - 2 * j + ℓ' - k')) • Q ∧
      (Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((k' + ℓ' + n : ℕ) : ℂ)) • Q =
        (-1 / (2 * ((k' + ℓ' + n : ℕ) : ℂ))) • (𝒮).dirac ((𝒮).twistedPos Q) ∧
      (𝒮).twistedPos Q = ((𝒮).twistedPos Q - (𝒮).pos ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') /
          ((k' + ℓ' + n : ℕ) : ℂ)) • Q)) + (𝒮).pos ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') /
          ((k' + ℓ' + n : ℕ) : ℂ)) • Q) ∧
      (𝒮).dirac ((𝒮).twistedPos Q - (𝒮).pos ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') /
          ((k' + ℓ' + n : ℕ) : ℂ)) • Q)) = 0 ∧
      (𝒮).dirac ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((k' + ℓ' + n : ℕ) : ℂ)) • Q) = 0) :=
  ⟨(𝒮).dirac_mul_twistedPos_add, dirac_twistedPos_fischer hn hQ hj⟩

/-- **(12)** [BDeSDeSES08, §4.2], p. 14: for `P̃_{k′,ℓ′}` with values in `𝕊ⱼ`, `k + ℓ = k′ + ℓ′`,
`∫P_{k,ℓ}(ω)†ωJ[ω]P̃(ω) dS = −i(n − 2j + ℓ′ − k′)/(k + ℓ + n) ∫P(ω)†P̃(ω) dS`. -/
theorem equation_12 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {j : ℕ} (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) :
    spherePair P ((𝒮).pos ((𝒮).twistedPos Q)) =
      (-Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q :=
  sphere_pos_twistedPos hn hP hPp hQ hQp h hj

/-- **(13)** [BDeSDeSES08, §4.2], p. 14: for `P_{k,ℓ}`, `P̃_{k′,ℓ′}` with values in `𝕊ⱼ`, `k + ℓ = k′ + ℓ′`, the
integral of (12) is invariant under `J`: `J[∫P†ωJ[ω]P̃ dS] = −i(n − 2j + ℓ′ − k′)/(k + ℓ + n) ∫P†P̃ dS`. -/
theorem equation_13 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {j : ℕ} (hj : (𝒮).spinEuler Q = (j : ℂ) • Q)
    (hJP : smoothJ n P = Complex.I ^ j • P) (hJQ : smoothJ n Q = Complex.I ^ j • Q) :
    coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q))) =
        (-Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q ∧
      coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q))) = spherePair P ((𝒮).pos ((𝒮).twistedPos Q)) :=
  coordJ_sphere_pos_twistedPos hn hP hPp hQ hQp h hj hJP hJQ

/-- **(14), (15)** [BDeSDeSES08, §4.2], pp. 14–16, with the `𝕊ⱼ` identities of the proof of Lemma 4.6 (i): for `P̃` with
values in `𝕊ⱼ`, `∫P†(n − β + ℓ)(n − β + ℓ′)P̃ = (n − j + ℓ)(n − j + ℓ′)∫P†P̃`,
`∫P†(n − β + ℓ)ΞΞ†P̃ = (n − j + ℓ)(n − j + ℓ′)/(k + ℓ + n)∫P†P̃`, `∫P†(β + k)(β + k′)P̃ = (j + k)(j + k′)∫P†P̃`,
`∫P†(β + k)Ξ†ΞP̃ = (j + k)(j + k′)/(k + ℓ + n)∫P†P̃`. -/
theorem equation_14_15 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {j : ℕ} (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) :
    spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) * ((n : Module.End ℂ (cliffordSmoothFun (n + n))) -
          (𝒮).spinEuler + (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      (((n : ℂ) - j + ℓ) * ((n : ℂ) - j + ℓ')) • spherePair P Q ∧
    spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hz * (𝒮).hzDagger) Q) =
      (((n : ℂ) - j + ℓ) * ((n : ℂ) - j + ℓ') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q ∧
    spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      (((j : ℂ) + k) * ((j : ℂ) + k')) • spherePair P Q ∧
    spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hzDagger * (𝒮).hz) Q) =
      (((j : ℂ) + k) * ((j : ℂ) + k') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q :=
  sphere_equation_14_15 hn hP hPp hQ hQp h hj

/-- **[BDeSDeSES08, §4.2], proof of Lemma 4.6, p. 15**: the spinor components of different degrees do not pair,
`P^{(j)†}P̃^{(p)} = 0` pointwise for `j ≠ p` (`I𝔣_A𝔣_B†I = 0`). -/
theorem lemma_4_6_spinor_components {P Q : cliffordSmoothFun (n + n)} {j j' : ℕ}
    (hP : (𝒮).spinEuler P = (j : ℂ) • P) (hQ : (𝒮).spinEuler Q = (j' : ℂ) • Q) (h : j ≠ j')
    (ξ : EuclideanSpace ℝ (Fin (n + n))) : cliffordCoordMul (cliffordDagger (n + n) (P ξ)) (Q ξ) = 0 :=
  cliffordCoordMul_dagger_eq_zero_of_spinEuler hP hQ h ξ

/-- **Proposition 4.7** [BDeSDeSES08, §4.2], pp. 16–19: `∫ e^{−|z|²/2}(H_{2p+2,k,ℓ}^{(i)}P)†H_{2q+2,k′,ℓ′}^{(j)}P̃ dV = 0`
for `p ≠ q`, `i, j = 3, 4`, `k + ℓ = k′ + ℓ′`. -/
theorem proposition_4_7 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {p q : ℕ} (hpq : p ≠ q) :
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₂ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₂ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 :=
  gaussPair_ghcEven_eq_zero hn hP hPp hQ hQp h hpq

/-- **(16)** [BDeSDeSES08, §4.2], pp. 17–18: for `p < q` the pairing of `H_{2p+2,k,ℓ}^{(3)}P` and `H_{2q+2,k′,ℓ′}^{(3)}P̃`
in polar coordinates, and its form after (17). -/
theorem equation_16 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {p q : ℕ} (hpq : p < q) :
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) =
        ((-1 : ℂ) ^ (p + 1) / 2) • (((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 2 * ℓ + 2 * n + 1) *
          ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (kTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ) •
            spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hzDagger * (𝒮).hz) Q) +
          ((-1 : ℂ) ^ (q + 1) / 2) • (((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
            r ^ (2 * k + 2 * ℓ + 2 * n - 1) * ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) *
              (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ) •
            spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
              ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q))) ∧
      gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) =
        ((-1 : ℂ) ^ (p + q) / 4 * ((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 2 * ℓ + 2 * n - 1) *
          ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ)) •
          (spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
              ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) -
            ((n + k + ℓ : ℕ) : ℂ) • spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
              (𝒮).hzDagger * (𝒮).hz) Q)) :=
  gaussPair_ghcEven₁_polar hn hP hPp hQ hQp h hpq

/-- **(17)** [BDeSDeSES08, §4.2], p. 18: for `p ≤ q`, with `n + k + ℓ = M + 1`,
`∫₀^∞ e^{−r²/2}r^{2k+2ℓ+2n+1}H̃_{2p}K_{2q} dr = (−1)^q/2 (n + k + ℓ)∫₀^∞ e^{−r²/2}r^{2k+2ℓ+2n−1}H̃_{2p}H̃_{2q} dr`. -/
theorem equation_17 (M : ℕ) {p q : ℕ} (h : p ≤ q) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 3) *
        ((hTildeReal (M + 1) p).eval (r ^ 2 / 2) * (kTildeReal (M + 1) q).eval (r ^ 2 / 2)) =
      (-1) ^ q / 2 * (M + 1 : ℕ) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 1) *
        ((hTildeReal (M + 1) p).eval (r ^ 2 / 2) * (hTildeReal (M + 1) q).eval (r ^ 2 / 2)) :=
  integral_hTildeReal_mul_kTildeReal_eq M h

/-! §4.3: degrees of different parity -/

/-- **Proposition 4.8** [BDeSDeSES08, §4.3], pp. 20: `∫ e^{−|z|²/2}(H_{2p+1,k,ℓ}^{(i)}P)†H_{2q+2,k′,ℓ′}^{(j)}P̃ dV = 0`,
`i = 1, 2`, `j = 3, 4`, for all `p`, `q` and all degrees. -/
theorem proposition_4_8 (hn : 0 < n) {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ')
    (hQp : IsPoly Q) (p q : ℕ) :
    gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 :=
  gaussPair_ghcOdd_ghcEven_eq_zero hn hP hPp hQ hQp p q

end CliffordAnalysis.BDeSDeSES08
