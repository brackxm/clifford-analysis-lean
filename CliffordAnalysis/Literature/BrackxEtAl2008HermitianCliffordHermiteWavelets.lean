/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianCliffordHermiteCWT
public import CliffordAnalysis.Hermitian.HermitianWaveletSphere
public import CliffordAnalysis.Hermitian.CliffordHermiteRadial

/-!
# [BDeSDeSS08b]: Hermitian Clifford–Hermite wavelets: an alternative approach

F. Brackx, H. De Schepper, N. De Schepper and F. Sommen, "Hermitian Clifford–Hermite wavelets: an
alternative approach," *Bull. Belg. Math. Soc. Simon Stevin* **15** (2008), no. 1, 87–107, DOI
10.36045/bbms/1203692449. Read in full on the journal scan (printed pages 87–107, which the
docstrings give) and on the authors' preprint "Hermitean Clifford–Hermite wavelets: an alternative
approach" (20 pp.), the same text.

The setting is the Toolbox's [BDeSS08b] (`Literature/BrackxEtAl2008HermiteanToolbox.lean`):
`ℂ_{2n} = ℂ ⊗ Cl_{0,2n}` (`complexEucGens`), the Witt basis `𝔣ⱼ`, `𝔣ⱼ†`, the Hermitean variables
`z`, `z†` and Dirac operators `∂_z`, `∂_z†` (`hz`, `hzDagger`, `hDirac`, `hDiracDagger` of a Dirac–Weyl
system, here of `smoothDiracWeylC (n + n)` on the smooth functions and `schwartzDiracWeyl (n + n)` on
`𝓢(ℝ^{2n}; ℂ_{2n})`), the Hermitean conjugation `cliffordDagger` on values; the Hermitean
Clifford–Hermite polynomials of §3 are those of [BDeSDeSS07] (`hCliffordHermiteOdd₁`, …,
`Hermitian/CliffordHermite.lean`), the mother wavelets `ψ^{(1)}, …, ψ^{(4)}` of §§4, 6 are
`hchWavelet₁`, …, `hchWavelet₄` (`Hermitian/HermitianCliffordHermiteWavelets.lean`), the Fourier
transform `F[f](U) = (2π)^{−n} ∫ e^{−i⟨X,U⟩} f(X) dV(X)` is mathlib's unitary Fourier transform
(`unitaryFourier`, `unitaryFourierL2`), the Hermitean frequency `w = ∑ⱼ 𝔣ⱼ wⱼ`, `wⱼ = uⱼ + i u_{n+j}`, is
`(complexEucGens (n + n)).hvec (zAt U)`, the idempotents `Ψ_h^±` of §2 are `psiPlus`, `psiMinus`
(`Hermitian/HermitianHeaviside.lean`), the CWTs `T_{(i)}` are `cliffordWaveletTransform (hchWaveletᵢ n p)`
of `Transform/CliffordWaveletTransform.lean`.

Where the formal statement departs from the paper:

* `L₂(ℝ^{2n})` is `Lp (CliffordCoordVec (n + n)) 2`, the `ℂ_{2n}`-valued square integrable functions
  in coordinates, with the `ℂ_{2n}`-valued inner product `⟨f, g⟩ = ∫ f†g` (`cliffordPairingC`);
* the Hilbert transforms `H_X`, `H_X|` of p. 93 are taken as the `L²` Fourier multipliers with the
  printed symbols `iU/|U|`, `iU|/|U|` (`hilbertXC`, `hilbertXJC`); the principal value convolutions of
  their display have the symbols `−iU/|U|`, `−iU|/|U|` (*Errata*), and the two readings give the same
  `H̃ = iH_XH_X|` (both factors change sign) and so the same `ℙ_h^±`, `ℋ^±` and everything after;
* the translation `b ∈ ℂΛₙ` with `B = b − b†` is the vector `B ∈ ℝ^{2n}` (`(X − B)/a = (z − b)/a −
  (z† − b†)/a`), `2 Re(w, b) = ⟨U, B⟩` (`re_sum_conj_zAt_mul_zAt`), and the measure
  `a^{−(2n+1)} da (−2i)^{−n} db ∧ db†` of the inner product `[F, G]` is `cliffordWaveletMeasure (n + n) 1`
  on `ℝ⁺ × ℝ^{2n}` (`dz ∧ dz† = (−2i)ⁿ dV`, `fourier_hermitean_constant`); the family `ψ^{a,b}` is
  `a^{−n} ψ((X − B)/a)` (`cliffordWaveletFamily`);
* the rotations of the wavelet kernels (§4, p. 96) act on functions by `H(s)[g](X) = s g(s̄ X s) s̄`
  (`smoothSpinH`); the invariance of the mother wavelets, printed "for any `s ∈ Spin(2n)`" for types
  one and two, is stated, as the paper uses it, for `s ∈ Ũ(n)` (`unitarySpin`, the paper's (2.4)); the
  kernels with rotation and (4.3) are stated for `s = 1`, the only case the transforms use;
* the reconstruction formulae (5.6) and their analogues are stated weakly: the Parseval formulae
  `[T h, T g] = C⟨h, g⟩` for `g ∈ ℋ^∓` and every `h ∈ L²`, which are the reconstruction tested against
  `h`;
* the vanishing moments are the integrals `∫ P†ψ` (`cliffordDagger` of the moment) for the moments
  `P` of degree below the order, and for `(z†z)ᵗ`, `(z z†)ᵗ`, `z(z†z)ˢ`, `z†(z z†)ˢ`; (5.2) and its
  analogues are stated for a Schwartz signal `g`, the `L²` signals entering through the Parseval
  formulae;
* "`P_h^+`" on p. 104 is read as `Ψ_h^+`; the sphere integrals of §6 are over `sphereMeasure (n + n)`
  with `a_{2n} = sphereArea (n + n)`, and `K_{2p}(r)`, `H̃_{2p}(r)` are `kTildeReal n p`, `hTildeReal n p`
  at `u = ½r²`.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25); the reader guide's errata list them
with the corrected forms.

This file is [BDeSDeSS08b]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem ClassicalAnalysis.AnticommInvolutions MeasureTheory

open Filter Topology

open scoped TensorProduct FourierTransform InnerProductSpace ContDiff

namespace CliffordAnalysis.BDeSDeSS08b

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

/-! §2: Hermitian Clifford analysis -/

section Abstract

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : DiracWeylSystem R (n + n))

/-- **[BDeSDeSS08b, §2], pp. 91–92**: `X = z − z†`, `∂_X = 2(∂_z† − ∂_z)`, `X| = (1/i)(z + z†)`,
`∂_{X|} = (2/i)(∂_z† + ∂_z)`. -/
theorem section_2_vectors :
    S.pos = S.hz - S.hzDagger ∧ S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      S.twistedPos = (-Complex.I) • (S.hz + S.hzDagger) ∧
      S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) :=
  ⟨S.pos_eq, S.dirac_eq, S.twistedPos_eq, S.twistedDirac_eq⟩

/-- **(2.2), (2.3)** [BDeSDeSS08b, §2], p. 92: `z² = (z†)² = 0`, `∂_z² = (∂_z†)² = 0`,
`Δ = −∂_X² = −∂_{X|}² = 4(∂_z∂_z† + ∂_z†∂_z)`, and `z z† + z†z = |z|²`. -/
theorem equation_2_2_2_3 :
    (S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
      S.hDiracDagger * S.hDiracDagger = 0) ∧
    (S.dirac * S.dirac = -S.laplacian ∧ S.twistedDirac * S.twistedDirac = -S.laplacian ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac)) ∧
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq :=
  ⟨⟨S.hz_mul_hz, S.hzDagger_mul_hzDagger, S.hDirac_mul_hDirac, S.hDiracDagger_mul_hDiracDagger⟩,
    ⟨S.dirac_mul_dirac, S.twistedDirac_mul_twistedDirac, S.laplacian_eq⟩, S.hz_mul_hzDagger_add⟩

/-- **(2.5)** [BDeSDeSS08b, §2], p. 93: the differentiation rules `F[∂_z f] = (i/2) w† F[f]`,
`F[∂_z† f] = (i/2) w F[f]`, for an element `F` with the commutation rules of the Fourier transform. -/
theorem equation_2_5 (T : DiracWeylFourier S) :
    T.F * S.hDirac = (Complex.I / 2) • (S.hzDagger * T.F) ∧
      T.F * S.hDiracDagger = (Complex.I / 2) • (S.hz * T.F) :=
  ⟨T.F_hDirac, T.F_hDiracDagger⟩

/-- **[BDeSDeSS08b, §2], p. 93**: the multiplication rules `F[z f] = 2i ∂_w† F[f]`,
`F[z† f] = 2i ∂_w F[f]`. -/
theorem section_2_multiplication (T : DiracWeylFourier S) :
    T.F * S.hz = (2 * Complex.I) • (S.hDiracDagger * T.F) ∧
      T.F * S.hzDagger = (2 * Complex.I) • (S.hDirac * T.F) :=
  ⟨T.F_hz, T.F_hzDagger⟩

end Abstract

/-- **(2.4)** [BDeSDeSS08b, §2], p. 92: `Ũ(n) = {s ∈ Spin(2n) | ∃θ ≥ 0 : s̄I = e^{−iθ}I}`. -/
theorem equation_2_4 (s : EuclideanCliffordAlgebra (n + n)) :
    s ∈ unitarySpin n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ ∃ θ : ℝ, 0 ≤ θ ∧
      oneTmul (star s) * (complexEucGens (n + n)).hermIdem =
        Complex.exp (-(θ * Complex.I)) • (complexEucGens (n + n)).hermIdem :=
  Iff.rfl

/-- **[BDeSDeSS08b, §2], p. 92**: `[∂_z, L(s)] = 0 = [∂_z†, L(s)]` for `s ∈ Ũ(n)`. -/
theorem section_2_invariance {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    (𝒮).hDirac * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDirac ∧
      (𝒮).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDiracDagger :=
  ⟨hDirac_comm_smoothSpinL hs, hDiracDagger_comm_smoothSpinL hs⟩

/-- **[BDeSDeSS08b, §2], p. 93**: the Fourier transform in the Hermitean variables: `⟨U, X⟩ =
2 Re(w, z)` and the constant `iⁿ/(4π)ⁿ · (−2i)ⁿ = (2π)^{−n}`, `dz ∧ dz† = (−2i)ⁿ dV(X)`. -/
theorem section_2_fourier (u x : EuclideanSpace ℝ (Fin (n + n))) :
    2 * ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (zAt u j) * zAt x j).re = inner ℝ u x ∧
      Complex.I ^ n / (4 * (Real.pi : ℂ)) ^ n * (-2 * Complex.I) ^ n = 1 / (2 * (Real.pi : ℂ)) ^ n :=
  ⟨re_sum_conj_zAt_mul_zAt u x, fourier_hermitean_constant⟩

/-- **(2.6)** [BDeSDeSS08b, §2], p. 93: the Parseval formula `⟨f, g⟩ = ⟨F[f], F[g]⟩` for the
`ℂ_{2n}`-valued inner product `⟨f, g⟩ = ∫ f†g`. -/
theorem equation_2_6 (f g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    ∫ x, cliffordPairingC (n + n) ((unitaryFourierL2 _ _ f : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
        ((unitaryFourierL2 _ _ g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x) =
      ∫ x, cliffordPairingC (n + n) ((f : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
        ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x) :=
  integral_cliffordPairingC_unitaryFourierL2 f g

/-- **[BDeSDeSS08b, §2], p. 93**: `H_X` and `H_X|` (the multipliers `iU/|U|`, `iU|/|U|`) are
anticommuting self-adjoint involutions of `L²`, `H_X ∘ H_X| = −H_X| ∘ H_X`, and `H̃ = iH_X ∘ H_X| =
−iH_X| ∘ H_X`, `n ≥ 1`. -/
theorem section_2_hilbert (hn : 0 < n) (f : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    AnticommInvolutions (hilbertXC n) (hilbertXJC n) ∧
      hTildeC n f = Complex.I • hilbertXC n (hilbertXJC n f) ∧
      hTildeC n f = -(Complex.I • hilbertXJC n (hilbertXC n f)) :=
  ⟨anticommInvolutions_hilbertXC hn, rfl, by
    rw [hTildeC, kOp_apply, (anticommInvolutions_hilbertXC hn).U_V, smul_neg]⟩

/-- **Lemma 2.1** [BDeSDeSS08b, §2], p. 93, `n ≥ 1`: `H̃` is a bounded (continuous linear) operator
on `L²`, norm preserving for `⟨f, g⟩ = ∫ f†g`, `H̃² = I`, self-adjoint, hence unitary, with the Fourier
spectrum `F[H̃f](U) = i (U|U/|U|²) F[f](U)` (`hTildeSymbolC = i H_X-symbol · H_X|-symbol`). -/
theorem lemma_2_1 (hn : 0 < n) (f g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (∫ x, cliffordPairingC (n + n) ((hTildeC n f : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
        ((hTildeC n g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x) =
      ∫ x, cliffordPairingC (n + n) ((f : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
        ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)) ∧
    hTildeC n * hTildeC n = 1 ∧ ContinuousLinearMap.adjoint (hTildeC n) = hTildeC n ∧
    hTildeC n f = opFourierMultiplierL2 hTildeSymbolC f ∧
    ∀ ξ : EuclideanSpace ℝ (Fin (n + n)), Complex.I • (hilbertXSymbolC ξ * hilbertXJSymbolC ξ) = hTildeSymbolC ξ :=
  ⟨integral_cliffordPairingC_hTildeC hn f g, hTildeC_mul_self hn, adjoint_hTildeC hn, hTildeC_eq f,
    hTildeSymbolC_eq⟩

/-- **(2.7)** [BDeSDeSS08b, §2], p. 94: `ℙ_h^± = ½(I ± H̃)` are idempotent projections with
`ℙ_h^+ + ℙ_h^− = I`, `ℙ_h^+ℙ_h^− = ℙ_h^−ℙ_h^+ = 0`, and `L² = ℙ_h^+[L²] ⊕ ℙ_h^−[L²]` orthogonally,
`g = ℙ_h^+g + ℙ_h^−g`. -/
theorem equation_2_7 (hn : 0 < n) (f g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (g = pPlus (hTildeC n) g + pMinus (hTildeC n) g ∧ pPlus (hTildeC n) (pPlus (hTildeC n) g) = pPlus (hTildeC n) g ∧
      pMinus (hTildeC n) (pMinus (hTildeC n) g) = pMinus (hTildeC n) g) ∧
    (pPlus (hTildeC n) (pMinus (hTildeC n) g) = 0 ∧ pMinus (hTildeC n) (pPlus (hTildeC n) g) = 0) ∧
    inner ℂ (pPlus (hTildeC n) f) (pMinus (hTildeC n) g) = 0 :=
  ⟨hTildeC_decomp hn g, (anticommInvolutions_hilbertXC hn).pPlus_pMinus_kOp g,
    (anticommInvolutions_hilbertXC hn).inner_pPlus_pMinus_kOp f g⟩

/-- **[BDeSDeSS08b, §2], p. 94**: in frequency space `F[ℙ_h^± g] = Ψ_h^± F[g]`, with
`Ψ_h^± = ½(1 ± iU|U/|U|²)`, `U = w − w†`, `U| = −i(w + w†)`, `Ψ_h^+ = w†w/|w|²`, `Ψ_h^− = w w†/|w|²`. -/
theorem section_2_spectrum (hn : 0 < n) (g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))))
    {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    (((𝓕 (pPlus (hTildeC n) g) : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) =ᵐ[volume] fun ξ => symL (psiPlus ξ)
          ((𝓕 g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) ξ)) ∧
    (((𝓕 (pMinus (hTildeC n) g) : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) =ᵐ[volume] fun ξ => symL (psiMinus ξ)
          ((𝓕 g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) ξ)) ∧
    psiPlus ξ = (1 / 2 : ℂ) • (1 + (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) • (Complex.I • (hermUJ ξ * hermU ξ))) ∧
    psiMinus ξ = (1 / 2 : ℂ) • (1 - (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) • (Complex.I • (hermUJ ξ * hermU ξ))) ∧
    hermU ξ = (complexEucGens (n + n)).hvec (zAt ξ) - (complexEucGens (n + n)).hvecDagger (zAt ξ) ∧
    hermUJ ξ = (-Complex.I) • ((complexEucGens (n + n)).hvec (zAt ξ) + (complexEucGens (n + n)).hvecDagger (zAt ξ)) :=
  ⟨fourier_pPlus_hTildeC hn g, fourier_pMinus_hTildeC hn g, HermHeaviside.psiP_eq _ hξ,
    HermHeaviside.psiM_eq _ hξ, hermU_eq ξ, hermUJ_eq ξ⟩

/-- **Lemma 2.2** [BDeSDeSS08b, §2], p. 94: `Ψ_h^+ + Ψ_h^− = 1`, `(Ψ_h^±)† = Ψ_h^±`,
`Ψ_h^+Ψ_h^− = Ψ_h^−Ψ_h^+ = 0`, `(Ψ_h^±)² = Ψ_h^±`. -/
theorem lemma_2_2 {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    psiPlus ξ + psiMinus ξ = 1 ∧
      (complexCliffordConj (n + n) (psiPlus ξ) = psiPlus ξ ∧
        complexCliffordConj (n + n) (psiMinus ξ) = psiMinus ξ) ∧
      (psiPlus ξ * psiMinus ξ = 0 ∧ psiMinus ξ * psiPlus ξ = 0) ∧
      (psiPlus ξ * psiPlus ξ = psiPlus ξ ∧ psiMinus ξ * psiMinus ξ = psiMinus ξ) :=
  psi_properties hξ

/-! §3: the Hermitian Clifford–Hermite polynomials -/

/-- **(3.1)** [BDeSDeSS08b, §3], pp. 94–95: the four types in Laguerre form,
`H_{2p+1}^{(1)} = (−1)^{p−1} 2^{p−1} p! z L_pⁿ(½|z|²)`, …,
`H_{2p+2}^{(4)} = (−1)^{p−1} 2^{p−1} p! ((n − β) L_pⁿ − ½ z z† L_p^{n+1})`. -/
theorem equation_3_1 (p : ℕ) :
    hCliffordHermiteOdd₁ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hz ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) ∧
    hCliffordHermiteOdd₂ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hzDagger ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) ∧
    hCliffordHermiteEven₁ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      ((𝒮).spinEuler ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hz ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n))))) ∧
    hCliffordHermiteEven₂ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler)
          ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n))))) :=
  hCliffordHermite_laguerre_paper p

/-- **[BDeSDeSS08b, §3], p. 95**: the orthogonality, for the pairs it holds for: the odd types for
all degrees when `i ≠ j` and different degrees when `i = j`, the even types for different degrees, and
odd against even (the printed claim for even types of different type and the same degree fails,
*Errata*). -/
theorem section_3_orthogonality (p q : ℕ) :
    ((p ≠ q → gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteOdd₁ n q) = 0 ∧
      gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteOdd₂ n q) = 0) ∧
      gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteOdd₂ n q) = 0 ∧
      gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteOdd₁ n q) = 0) ∧
    (p ≠ q → gaussPair (hCliffordHermiteEven₁ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
      gaussPair (hCliffordHermiteEven₂ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
      gaussPair (hCliffordHermiteEven₁ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
      gaussPair (hCliffordHermiteEven₂ n p) (hCliffordHermiteEven₁ n q) = 0) ∧
    (gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
      gaussPair (hCliffordHermiteOdd₁ n p) (hCliffordHermiteEven₂ n q) = 0 ∧
      gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteEven₁ n q) = 0 ∧
      gaussPair (hCliffordHermiteOdd₂ n p) (hCliffordHermiteEven₂ n q) = 0) :=
  ⟨⟨gaussPair_odd_same p q, gaussPair_odd_cross p q⟩, gaussPair_even_ne p q, gaussPair_odd_even p q⟩

/-! §4: the wavelet kernels of the first type -/

/-- **[BDeSDeSS08b, §§4, 6], pp. 95, 99, 100, 103**: the mother wavelets
`ψ_{2p+1}^{(1)} = ∂_z†Δᵖ e^{−|z|²/2} = H_{2p+1}^{(1)} e^{−|z|²/2}`, …, and
`ψ^{(1)} = 4ᵖ ∂_z†(∂_z∂_z†)ᵖ e^{−|z|²/2}`, `ψ^{(2)} = 4ᵖ ∂_z(∂_z†∂_z)ᵖ e^{−|z|²/2}`,
`ψ^{(3)} = 4ᵖ(∂_z∂_z†)^{p+1} e^{−|z|²/2}`, `ψ^{(4)} = 4ᵖ(∂_z†∂_z)^{p+1} e^{−|z|²/2}`. -/
theorem section_4_mother_wavelets (p : ℕ) :
    (toSmoothC (hchWavelet₁ n p) = gaussianMulC _ (hCliffordHermiteOdd₁ n p) ∧
      toSmoothC (hchWavelet₂ n p) = gaussianMulC _ (hCliffordHermiteOdd₂ n p) ∧
      toSmoothC (hchWavelet₃ n p) = gaussianMulC _ (hCliffordHermiteEven₁ n p) ∧
      toSmoothC (hchWavelet₄ n p) = gaussianMulC _ (hCliffordHermiteEven₂ n p)) ∧
    hchWavelet₁ n p = ((4 : ℂ) ^ p) • ((schwartzDiracWeyl (n + n)).hDiracDagger *
        ((schwartzDiracWeyl (n + n)).hDirac * (schwartzDiracWeyl (n + n)).hDiracDagger) ^ p) (gaussianC (n + n)) ∧
      hchWavelet₂ n p = ((4 : ℂ) ^ p) • ((schwartzDiracWeyl (n + n)).hDirac *
        ((schwartzDiracWeyl (n + n)).hDiracDagger * (schwartzDiracWeyl (n + n)).hDirac) ^ p) (gaussianC (n + n)) ∧
      hchWavelet₃ n p = ((4 : ℂ) ^ p) • (((schwartzDiracWeyl (n + n)).hDirac *
        (schwartzDiracWeyl (n + n)).hDiracDagger) ^ (p + 1)) (gaussianC (n + n)) ∧
      hchWavelet₄ n p = ((4 : ℂ) ^ p) • (((schwartzDiracWeyl (n + n)).hDiracDagger *
        (schwartzDiracWeyl (n + n)).hDirac) ^ (p + 1)) (gaussianC (n + n)) :=
  ⟨toSmoothC_hchWavelet p, hchWavelet_eq_four_pow p⟩

/-- **(4.1)** [BDeSDeSS08b, §4], p. 95, and §6, pp. 99, 101, 103: the zero momentum
`∫ ψ^{(i)} dV = 0` of the four types. -/
theorem equation_4_1 (p : ℕ) :
    ∫ x, hchWavelet₁ n p x = 0 ∧ ∫ x, hchWavelet₂ n p x = 0 ∧ ∫ x, hchWavelet₃ n p x = 0 ∧
      ∫ x, hchWavelet₄ n p x = 0 :=
  integral_hchWavelet p

/-- **(4.2)** [BDeSDeSS08b, §4], p. 95, and §6, pp. 100, 101, 104: the Fourier transforms
`F[ψ^{(1)}](w) = (−1)ᵖ (i/2) w|w|^{2p}e^{−|w|²/2}`, `F[ψ^{(2)}] = (−1)ᵖ (i/2) w†|w|^{2p}e^{−|w|²/2}`,
`F[ψ^{(3)}] = (−1)^{p+1} ¼ (w†w)|w|^{2p}e^{−|w|²/2}`, `F[ψ^{(4)}] = (−1)^{p+1} ¼ (w w†)|w|^{2p}e^{−|w|²/2}`. -/
theorem equation_4_2 (hn : 0 < n) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    unitaryFourier _ _ (hchWavelet₁ n p) ξ =
        ((-1 : ℂ) ^ p * (Complex.I / 2) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((complexEucGens (n + n)).hvec (zAt ξ)) ∧
      unitaryFourier _ _ (hchWavelet₂ n p) ξ =
        ((-1 : ℂ) ^ p * (Complex.I / 2) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((complexEucGens (n + n)).hvecDagger (zAt ξ)) ∧
      unitaryFourier _ _ (hchWavelet₃ n p) ξ =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((complexEucGens (n + n)).hvecDagger (zAt ξ) * (complexEucGens (n + n)).hvec (zAt ξ)) ∧
      unitaryFourier _ _ (hchWavelet₄ n p) ξ =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
          coordOf ((complexEucGens (n + n)).hvec (zAt ξ) * (complexEucGens (n + n)).hvecDagger (zAt ξ)) :=
  unitaryFourier_hchWavelet hn p ξ

/-- **[BDeSDeSS08b, §4], p. 96, and §6, pp. 100, 103, 104**: the vanishing moments
`∫ P_q† ψ^{(i)} dV = 0` for every polynomial `P_q` of degree `q` below the order of the wavelet. -/
theorem section_4_vanishing_moments (p : ℕ) {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : PolyLE f d) :
    (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₁ n p x) = 0) ∧
      (d < 2 * p + 1 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₂ n p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₃ n p x) = 0) ∧
      (d < 2 * p + 2 → ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₄ n p x) = 0) :=
  integral_hchWavelet_moments p hf

/-- **[BDeSDeSS08b, §4], p. 96, and §6, pp. 100, 103, 104**: the moments `(z†z)ᵗ`, `(z z†)ᵗ`, `z(z†z)ˢ`,
`z†(z z†)ˢ` vanish against `ψ^{(1)}`, `ψ^{(2)}` for `t ≤ p`, `s < p` and against `ψ^{(3)}`, `ψ^{(4)}` for
`t, s ≤ p`. -/
theorem section_4_moments_list (p : ℕ) :
    (∀ t ≤ p, ∀ s < p,
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hz (momentZdZ n s) x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hzDagger (momentZZd n s) x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₂ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₂ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hz (momentZdZ n s) x)) (hchWavelet₂ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hzDagger (momentZZd n s) x)) (hchWavelet₂ n p x) = 0) ∧
    (∀ t ≤ p, ∀ s ≤ p,
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hz (momentZdZ n s) x)) (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hzDagger (momentZZd n s) x)) (hchWavelet₃ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₄ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₄ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hz (momentZdZ n s) x)) (hchWavelet₄ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hzDagger (momentZZd n s) x)) (hchWavelet₄ n p x) = 0) :=
  integral_hchWavelet_moments_list p

/-- **[BDeSDeSS08b, §4], p. 96**: for `s ∈ Ũ(n)` the `h`-transformation `h(s)[a] = s a s̄` maps
`ℂΛ¹ₙ` to `ℂΛ¹ₙ` and `ℂΛ†¹ₙ` to `ℂΛ†¹ₙ`: `s z s̄ = ∑ aⱼ 𝔣ⱼ`, `s z† s̄ = ∑ bⱼ 𝔣ⱼ†`. -/
theorem section_4_h_transformation {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (w : Fin n → ℂ) :
    (∃ a : Fin n → ℂ, oneTmul s * (complexEucGens (n + n)).hvec w * oneTmul (star s) =
      ∑ j, a j • (complexEucGens (n + n)).witt j) ∧
    ∃ b : Fin n → ℂ, oneTmul s * (complexEucGens (n + n)).hvecDagger w * oneTmul (star s) =
      ∑ j, b j • (complexEucGens (n + n)).wittDagger j :=
  ⟨exists_conj_hvec_eq hs w, exists_conj_hvecDagger_eq hs w⟩

/-- **(4.3)** [BDeSDeSS08b, §4], p. 96, for `s = 1`: `F[ψ^{a,b}](u) = aⁿ e^{−i⟨B,u⟩} F[ψ](au)` in the
unnormalized transform `cliffordHat` (`2 Re(w, b) = ⟨U, B⟩`). -/
theorem equation_4_3 (ψ : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) {a : ℝ} (ha : 0 < a)
    (b u : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordHat (cliffordWaveletFamily ψ a b) u =
      (a ^ (((n + n : ℕ) : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, u⟫_ℝ)) • cliffordHat ψ (a • u)) :=
  (cliffordHat_cliffordWaveletFamily ψ ha b u).2

/-- **[BDeSDeSS08b, §§4, 6], pp. 97, 100, 102, 104**: the mother wavelets of the four types are
`Ũ(n)`-invariant, `s ψ(s̄ X s) s̄ = ψ(X)` for `s ∈ Ũ(n)`. -/
theorem section_4_invariance {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) (p : ℕ) :
    smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) = toSmoothC (hchWavelet₁ n p) ∧
      smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₂ n p)) = toSmoothC (hchWavelet₂ n p) ∧
      smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₃ n p)) = toSmoothC (hchWavelet₃ n p) ∧
      smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₄ n p)) = toSmoothC (hchWavelet₄ n p) :=
  smoothSpinH_hchWavelet hs p

/-! §5: the CWT of the first type -/

/-- **(5.2)** [BDeSDeSS08b, §5], p. 97, and §6, pp. 100, 102, 104: the transforms in frequency space,
`T_{(1)}[g](a, b) = (−1)^{p+1} (i/2) a^{n+2p+1} ∫ e^{2i Re(w,b)} |w|^{2p} e^{−a²|w|²/2} w† F[g] dV(U)`,
`T_{(2)}` with `w`, `T_{(3)}[g](a, b) = (−1)^{p+1}/4 a^{n+2p+2} ∫ e^{2i Re(w,b)} |w|^{2p} e^{−a²|w|²/2} (w†w)
F[g] dV(U)`, `T_{(4)}` with `w w†`. -/
theorem equation_5_2 (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n)))
    (g : CliffordSchwartz (n + n)) :
    cliffordWaveletTransform (hchWavelet₁ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (Complex.I / 2) * (a ^ (n + 2 * p + 1) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((complexEucGens (n + n)).hvecDagger (zAt u))) (unitaryFourier _ _ g u) ∧
      cliffordWaveletTransform (hchWavelet₂ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (Complex.I / 2) * (a ^ (n + 2 * p + 1) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((complexEucGens (n + n)).hvec (zAt u))) (unitaryFourier _ _ g u) ∧
      cliffordWaveletTransform (hchWavelet₃ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (a ^ (n + 2 * p + 2) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((complexEucGens (n + n)).hvecDagger (zAt u) *
              (complexEucGens (n + n)).hvec (zAt u))) (unitaryFourier _ _ g u) ∧
      cliffordWaveletTransform (hchWavelet₄ n p) g a b =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4) * (a ^ (n + 2 * p + 2) : ℝ)) • ∫ u,
          Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
            cliffordCoordMul (coordOf ((complexEucGens (n + n)).hvec (zAt u) *
              (complexEucGens (n + n)).hvecDagger (zAt u))) (unitaryFourier _ _ g u) :=
  hchCWT_frequency hn p ha b g

/-- **[BDeSDeSS08b, §5], p. 98, and §6, pp. 100, 102, 104**: the kernels: `T_{(1)}[g⁺] = 0`,
`T_{(4)}[g⁺] = 0` for `g⁺ ∈ ℋ⁺`, `T_{(2)}[g⁻] = 0`, `T_{(3)}[g⁻] = 0` for `g⁻ ∈ ℋ⁻`, so that
`T_{(1)}[g] = T_{(1)}[g⁻]`, `T_{(2)}[g] = T_{(2)}[g⁺]`, `T_{(3)}[g] = T_{(3)}[g⁺]`, `T_{(4)}[g] = T_{(4)}[g⁻]`. -/
theorem section_5_kernels (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n)))
    (g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    ((pPlus (hTildeC n) g = g → cliffordWaveletTransform (hchWavelet₁ n p) g a b = 0 ∧
      cliffordWaveletTransform (hchWavelet₄ n p) g a b = 0) ∧
    (pMinus (hTildeC n) g = g → cliffordWaveletTransform (hchWavelet₂ n p) g a b = 0 ∧
      cliffordWaveletTransform (hchWavelet₃ n p) g a b = 0)) ∧
    (cliffordWaveletTransform (hchWavelet₁ n p) g a b =
        cliffordWaveletTransform (hchWavelet₁ n p) (pMinus (hTildeC n) g) a b ∧
      cliffordWaveletTransform (hchWavelet₂ n p) g a b =
        cliffordWaveletTransform (hchWavelet₂ n p) (pPlus (hTildeC n) g) a b ∧
      cliffordWaveletTransform (hchWavelet₃ n p) g a b =
        cliffordWaveletTransform (hchWavelet₃ n p) (pPlus (hTildeC n) g) a b ∧
      cliffordWaveletTransform (hchWavelet₄ n p) g a b =
        cliffordWaveletTransform (hchWavelet₄ n p) (pMinus (hTildeC n) g) a b) :=
  ⟨hchCWT_kernel hn p ha b, hchCWT_eq_proj hn p ha b g⟩

/-- **(5.4)** [BDeSDeSS08b, §5], p. 99: the admissibility kernel of type one,
`F[ψ^{(1)}](rξ)(F[ψ^{(1)}](rξ))† = ¼ r^{4p+2} e^{−r²} ξξ†` and
`∫₀^∞ F[ψ^{(1)}](aw)(F[ψ^{(1)}](aw))† da/a = (2p)!/8 Ψ_h^−`. -/
theorem equation_5_4 (hn : 0 < n) (p : ℕ) {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    (∀ a : ℝ, 0 < a → cliffordCoordMul (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))) =
      ((1 / 4 * ((a * ‖ξ‖) ^ (4 * p + 2) * Real.exp (-(a * ‖ξ‖) ^ 2)) : ℝ) : ℂ) • coordOf (psiMinus ξ)) ∧
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))) =
      (((2 * p).factorial / 8 : ℝ) : ℂ) • coordOf (psiMinus ξ) :=
  hchWavelet_admissibility_odd hn p hξ

/-- **(5.5), (5.6)** [BDeSDeSS08b, §5], p. 99, **(6.1)** §6.1, p. 101, and §§6.2–6.3, pp. 104–105:
the Parseval formulae `[T_{(i)}h, T_{(i)}g] = C_{(i)} ⟨h, g⟩` on `ℋ^∓`, `C_{(1)} = C_{(2)} = (2π)^{2n}(2p)!/8`,
`C_{(3)} = C_{(4)} = (2π)^{2n}(2p+1)!/32`, for every `h ∈ L²`: the isometries and, tested against `h`, the
reconstruction formulae. -/
theorem equation_5_5 (hn : 0 < n) (p : ℕ)
    (h g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (pMinus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₁ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₁ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p).factorial / 8 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
            ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)) ∧
    (pPlus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₂ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₂ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p).factorial / 8 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
            ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)) ∧
    (pPlus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₃ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₃ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p + 1).factorial / 32 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
            ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)) ∧
    (pMinus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₄ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₄ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p + 1).factorial / 32 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
            ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)) :=
  hchCWT_parseval hn p h g

/-! §6: the types two, three and four -/

/-- **[BDeSDeSS08b, §6.1], p. 99, and §6.2, p. 102**: on the unit sphere `∫ Ξ† dS = ∫ Ξ dS = 0` and
`∫ Ξ†Ξ dS = (β/n) a_{2n}`. -/
theorem section_6_sphere (hn : 0 < n) :
    ∫ η : unitSphere (n + n), coordOf ((complexEucGens (n + n)).hvecDagger
        (zAt (η : EuclideanSpace ℝ (Fin (n + n))))) ∂sphereMeasure (n + n) = 0 ∧
    ∫ η : unitSphere (n + n), coordOf ((complexEucGens (n + n)).hvec
        (zAt (η : EuclideanSpace ℝ (Fin (n + n))))) ∂sphereMeasure (n + n) = 0 ∧
    ∫ η : unitSphere (n + n), coordOf ((complexEucGens (n + n)).hvecDagger (zAt (η : EuclideanSpace ℝ (Fin (n + n)))) *
        (complexEucGens (n + n)).hvec (zAt (η : EuclideanSpace ℝ (Fin (n + n))))) ∂sphereMeasure (n + n) =
      ((sphereArea (n + n) / n : ℝ) : ℂ) • coordOf (complexEucGens (n + n)).spinElt :=
  ⟨integral_sphere_hvecDagger, integral_sphere_hvec, integral_sphere_hvecDagger_mul_hvec hn⟩

/-- **[BDeSDeSS08b, §6.1], p. 99, and §6.2, p. 101**: `H_{2p+1}^{(2)} = (−1)ᵖ(−½z†)H̃_{2p}`,
`H_{2p+2}^{(3)} = z†z K_{2p} + (−1)^{p+1}½ β H̃_{2p}`, and `H_{2p+2}(X) = (−1)^{p+1} 4 (r²K_{2p} +
(−1)^{p+1}(n/2) H̃_{2p})` through `H^{(3)} + H^{(4)}`. -/
theorem section_6_radial (p : ℕ) :
    hCliffordHermiteOdd₂ n p = ((-1 : ℂ) ^ p * (-1 / 2)) • (𝒮).hzDagger (hTildeFun n p) ∧
    hCliffordHermiteEven₁ n p = (𝒮).hzDagger ((𝒮).hz (kTildeFun n p)) +
      ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (𝒮).spinEuler (hTildeFun n p) ∧
    hCliffordHermiteEven₁ n p + hCliffordHermiteEven₂ n p =
        (𝒮).hNormSq (kTildeFun n p) + ((1 / 2 : ℂ) * (-1) ^ (p + 1) * n) • hTildeFun n p ∧
    hCliffordHermiteEven₁ n p + hCliffordHermiteEven₂ n p =
        ((-1 : ℂ) ^ (p + 1) * (1 / 4)) • (((𝒮).gaussShift.dirac) ^ (2 * p + 2)) (smoothOneC (n + n)) :=
  ⟨(odd_eq_hTildeFun p).2, (even_eq_kTildeFun p).1, even_add_eq_kTildeFun p, even_add_eq_rchp p⟩

/-- **[BDeSDeSS08b, §6.2], p. 102**: the radial identity
`∫_{ℝ^{2n}} e^{−r²/2} (r²K_{2p}(r) + (−1)^{p+1}(n/2) H̃_{2p}(r)) dV(X) = 0` and
`∫₀^∞ e^{−r²/2} r^{2n+1} K_{2p}(r) dr = (−1)ᵖ (n/2) ∫₀^∞ e^{−r²/2} r^{2n−1} H̃_{2p}(r) dr`. -/
theorem section_6_2_radial_identity (hn : 0 < n) (p : ℕ) :
    ∫ x : EuclideanPoint (n + n), Real.exp (-euclideanNorm x ^ 2 / 2) *
      (euclideanNorm x ^ 2 * (kTildeReal n p).eval (euclideanNorm x ^ 2 / 2) +
        (-1) ^ (p + 1) * (n / 2) * (hTildeReal n p).eval (euclideanNorm x ^ 2 / 2)) = 0 ∧
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * n + 1) * (kTildeReal n p).eval (r ^ 2 / 2) =
      (-1) ^ p * (n / 2) * ∫ r in Set.Ioi (0 : ℝ),
        Real.exp (-r ^ 2 / 2) * r ^ (2 * n - 1) * (hTildeReal n p).eval (r ^ 2 / 2) :=
  ⟨integral_kTilde_hTilde_eq_zero hn p, integral_kTildeReal_eq hn p⟩

/-- **Lemma 6.1** [BDeSDeSS08b, §6.2], p. 102: `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` commutes with every `s ∈ Ũ(n)`. -/
theorem lemma_6_1 {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    oneTmul s * (complexEucGens (n + n)).spinElt = (complexEucGens (n + n)).spinElt * oneTmul s :=
  spinElt_commute_unitarySpin hs

/-- **[BDeSDeSS08b, §6.2], pp. 103–104**: the admissibility kernel of type three,
`F[ψ^{(3)}](rξ)(F[ψ^{(3)}](rξ))† = (1/16) r^{4p+4} e^{−r²} (ξ†ξ)²` and
`∫₀^∞ F[ψ^{(3)}](aw)(F[ψ^{(3)}](aw))† da/a = (2p+1)!/32 Ψ_h^+`. -/
theorem section_6_2_kernel (hn : 0 < n) (p : ℕ) {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    (∀ a : ℝ, 0 < a → cliffordCoordMul (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))) =
      ((1 / 16 * ((a * ‖ξ‖) ^ (4 * p + 4) * Real.exp (-(a * ‖ξ‖) ^ 2)) : ℝ) : ℂ) • coordOf (psiPlus ξ)) ∧
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₃ n p) (a • ξ))) =
      (((2 * p + 1).factorial / 32 : ℝ) : ℂ) • coordOf (psiPlus ξ) :=
  hchWavelet_admissibility_even hn p hξ

/-! §7: final remarks -/

/-- **[BDeSDeSS08b, §7], p. 106**: `ψ_{2p+1}(X) = (−1)^{p−1} 2 (ψ^{(1)} − ψ^{(2)})`,
`ψ_{2p+1}(X|) = (−1)^{p−1} (2/i) (ψ^{(1)} + ψ^{(2)})`, `ψ_{2p+2}(X) = ψ_{2p+2}(X|) = (−1)^{p−1} 4 (ψ^{(3)} + ψ^{(4)})`. -/
theorem section_7_wavelets (p : ℕ) :
    cliffordHermiteWaveletC (n + n) (2 * p + 1) = ((2 : ℂ) * (-1) ^ (p + 1)) • (hchWavelet₁ n p - hchWavelet₂ n p) ∧
    twistedWavelet n (2 * p + 1) = ((2 / Complex.I) * (-1) ^ (p + 1)) • (hchWavelet₁ n p + hchWavelet₂ n p) ∧
    cliffordHermiteWaveletC (n + n) (2 * p + 2) = ((4 : ℂ) * (-1) ^ (p + 1)) • (hchWavelet₃ n p + hchWavelet₄ n p) ∧
    twistedWavelet n (2 * p + 2) = cliffordHermiteWaveletC (n + n) (2 * p + 2) :=
  ⟨cliffordHermiteWaveletC_odd p, twistedWavelet_odd p, cliffordHermiteWaveletC_even p, twistedWavelet_even p⟩

/-- **[BDeSDeSS08b, §7], p. 106**: the admissibility constants `C_ℓ = (2π)^{2n}(ℓ − 1)!/2` of the
Clifford–Hermite CWT, `ℓ ≥ 1`. -/
theorem section_7_admissibility (hn : 0 < n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    CliffordWaveletAdmissible (cliffordHermiteWaveletC (n + n) ℓ) (cliffordHermiteAdmissibility (n + n) ℓ) ∧
      cliffordHermiteAdmissibility (n + n) ℓ = (2 * Real.pi) ^ (n + n) * (ℓ - 1).factorial / 2 :=
  ⟨cliffordWaveletAdmissible_cliffordHermiteWaveletC (by omega) hℓ, cliffordHermiteAdmissibility_eq (by omega) hℓ⟩

/-- **[BDeSDeSS08b, §7], p. 106**: the refinement `G_{2p+1}(a, B) = (−1)^{p−1} 2 (T_{(1)}[g⁻] − T_{(2)}[g⁺])`,
`G_{2p+2}(a, B) = 4(−1)^{p−1} (T_{(3)}[g⁺] + T_{(4)}[g⁻])`. -/
theorem section_7_refinement (hn : 0 < n) (p : ℕ) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n)))
    (g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 1)) g a b =
        ((2 : ℂ) * (-1) ^ (p + 1)) • (cliffordWaveletTransform (hchWavelet₁ n p) (pMinus (hTildeC n) g) a b -
          cliffordWaveletTransform (hchWavelet₂ n p) (pPlus (hTildeC n) g) a b) ∧
      cliffordWaveletTransform (cliffordHermiteWaveletC (n + n) (2 * p + 2)) g a b =
        ((4 : ℂ) * (-1) ^ (p + 1)) • (cliffordWaveletTransform (hchWavelet₃ n p) (pPlus (hTildeC n) g) a b +
          cliffordWaveletTransform (hchWavelet₄ n p) (pMinus (hTildeC n) g) a b) :=
  hchCWT_refines hn p ha b g

/-! Errata -/

/-- **[BDeSDeSS08b, §3], p. 95, as printed, is false** for `n ≥ 2`: "for arbitrary degrees `k, ℓ` and
indices `i, j = 1, 2, 3, 4`, `∫ e^{−|z|²/2} (H_k^{(i)})† H_ℓ^{(j)} dV = 0`, with `k ≠ ℓ` when `i = j`"
fails for the even types of different type and the same degree, `⟨H_2^{(3)}, H_2^{(4)}⟩ ≠ 0` (the
erratum of [BDeSDeSS07, Proposition 4.6]). -/
theorem section_3_orthogonality_printed (hn : 2 ≤ n) :
    ¬ ∀ p q : ℕ, ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul
      (cliffordDagger (n + n) (hCliffordHermiteEven₁ n p ξ)) (hCliffordHermiteEven₂ n q ξ) = 0 :=
  fun h => gaussPair_even₁_zero_even₂_zero_ne_zero hn (h 0 0)

/-- **[BDeSDeSS08b, §2], p. 93, as printed, is false**: with the paper's Fourier transform
`F[f](U) = (2π)^{−n} ∫ e^{−i⟨X,U⟩} f dV` (p. 92), "the Fourier spectrum of `H_X[f] = (2/a_{2n+1}) Pv X/r^{2n+1} ∗ f`
is `i (U/|U|) F[f](U)`" fails: its `eⱼ`-component for a real test function `ψ`, the principal value
`lim_{ε→0+} (2/a_{2n+1}) ∫_{|w|>ε} wⱼ|w|^{−2n−1} ψ(X − w) dw`, is not `F⁻¹[i uⱼ/|U| F[ψ]]` (in mathlib's
normalization, which differs from the paper's by a positive dilation of `U`, leaving the degree-zero
symbol unchanged); the spectrum is `−i U/|U|` (`tendsto_fourierInv_rieszL2Symbol_mul`), and likewise
`−i U|/|U|` for `H_X|`. -/
theorem section_2_hilbert_spectrum_printed (hn : 0 < n) :
    ¬ ∀ (ψ : EuclideanPoint (n + n) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin (n + n))
      (z : EuclideanSpace ℝ (Fin (n + n))),
      Tendsto (fun ε : ℝ => (((2 / sphereArea (n + n + 1)) *
          ∫ w in {w : EuclideanPoint (n + n) | ε < euclideanNorm w},
            w j / euclideanNorm w * (euclideanNorm w ^ (-((n + n : ℕ) : ℝ)) *
              ψ (euclideanSpaceEquiv (n + n) z - w)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) *
          𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin (n + n)) → ℂ) ξ) z)) :=
  not_forall_tendsto_rieszPrincipalValue_I_symbol (by omega)

end CliffordAnalysis.BDeSDeSS08b
