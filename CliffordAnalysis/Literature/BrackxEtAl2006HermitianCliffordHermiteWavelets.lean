/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianWaveletKernels

/-!
# [BDeSDeSS06]: Hermitian Clifford–Hermite wavelets

F. Brackx, H. De Schepper, N. De Schepper and F. Sommen, "Hermitian Clifford–Hermite wavelets," in
K. Gürlebeck and C. Könke (eds.), *17th International Conference on the Application of Computer
Science and Mathematics in Architecture and Civil Engineering* (IKM 2006, Weimar, 12–14 July 2006),
digital proceedings, 13 pp. Read in full on the authors' PDF in the proceedings' format, whose page
numbers the docstrings give. It is reference [3] of [BDeSDeSS08b], which redoes its construction.

The setting is that of [BDeSDeSS08b] (`Literature/BrackxEtAl2008HermitianCliffordHermiteWavelets.lean`):
`ℂ_{2n} = ℂ ⊗ Cl_{0,2n}` (`complexEucGens`), the Witt basis `𝔣ⱼ`, `𝔣ⱼ†`, the Hermitean variables and
Dirac operators of `smoothDiracWeylC (n + n)` on the smooth functions and of `schwartzDiracWeyl (n + n)`
on `𝓢(ℝ^{2n}; ℂ_{2n})`, the Hermitean conjugation `cliffordDagger` on values; the Hermitean
Clifford–Hermite polynomials of §3 are those of [BDeSDeSS07] (`hCliffordHermiteOdd₁`, …,
`Hermitian/CliffordHermite.lean`), the mother wavelets of §4 are `hchWavelet₁`, …, `hchWavelet₄`
(`Hermitian/HermitianCliffordHermiteWavelets.lean`), the Fourier transform
`F[f](U) = (2π)^{−n} ∫ e^{−i⟨U,X⟩} f(X) dV(X)` is mathlib's `unitaryFourier`, the Hermitean frequency
`w = ∑ⱼ 𝔣ⱼ wⱼ` is `(complexEucGens (n + n)).hvec (zAt U)`, the action of a spin element on functions
is `H(s)[g](X) = s g(s̄ X s) s̄` (`smoothSpinH`), the CWT `G` is `cliffordWaveletTransform` of
`Transform/CliffordWaveletTransform.lean`, with the kernels `ψ^{a,b}(X) = a^{−n} ψ((X − B)/a)`
(`cliffordWaveletFamily`). New here (`Hermitian/HermitianWaveletKernels.lean`): the oddness of
`H_{2p+1}^{(1)}`, the kernels with rotation, and the two refutations below.

Where the formal statement departs from the paper:

* the norm: §2 defines `|λ| = [λ†λ]₀^{1/2}` on `ℂ_{2n}`, which gives `|z|² = ½ r²`, while from §3 on
  the paper writes `|z| = |z†| = |X| = r`; read with `|z|² = |z†|² = ∑ⱼ |zⱼ|² = r²` for the Hermitean
  vectors, as the paper uses it, and so `|F[ψ](w)|²` on p. 11 as `¼|w|^{4p+2}e^{−|w|²}` (in the norm of
  §2 it is `⅛|w|^{4p+2}e^{−|w|²}`);
* the expressions of `(z†z)ˢ`, `(z z†)ˢ`, `z(z†z)ˢ`, `z†(z z†)ˢ` "as a combination of" Hermitean
  Clifford–Hermite polynomials of the same type (p. 8) are not stated (the constant term needs the
  degree-zero `1` with a Clifford coefficient on the right); the vanishing moments are proved from the
  degree bound, `∫ P†ψ = 0` for every polynomial `P` of degree `< 2p + 1`, through the orthogonality of
  [BDeSDeSS07]; the moments `∫ Pψ` of the paper are stated as `∫ P†ψ` (the list is closed under `†`);
* the translation `b ∈ ℂΛₙ`, `B = b − b†`, is the vector `B ∈ ℝ^{2n}` (`2 Re(w, b) = ⟨U, B⟩`,
  `re_sum_conj_zAt_mul_zAt`), and `db ∧ db†`, `dw ∧ dw†`, `dz ∧ dz†` in the inner products of
  pp. 10–11 are read as `dV`, as the last display of p. 11 requires (`dz ∧ dz† = (−2i)ⁿ dV`);
* the kernels with rotation (4.4) are `a^{−n} H(s)[ψ]((X − B)/a)`; for `s ∈ Ũ(n)` they equal
  `ψ^{a,b}` by the `Ũ(n)`-invariance of `ψ_{2p+1}^{(1)}`, so `G(a, b, s)` does not depend on `s`, the
  Fourier rules of p. 9 are stated through this, and the integral over `Ũ(n)` in `⟨G₁, G₂⟩` (p. 10) is
  a constant factor, absorbed in `C`; (5.2) is stated for a Schwartz signal;
* the admissibility constant: the definition of `C` on p. 11 is stated through the Clifford-valued
  kernel `∫₀^∞ F[ψ](aw)(F[ψ](aw))† da/a = (2p)!/8 Ψ_h^−` of [BDeSDeSS08b, (5.4)] and the radial
  integral of its final display.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration; the reader guide's errata list them
with the corrected forms.

This file is [BDeSDeSS06]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem MeasureTheory

open scoped TensorProduct

namespace CliffordAnalysis.BDeSDeSS06

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

/-! §2: Hermitian Clifford analysis -/

/-- **[BDeSDeSS06, §2], p. 3**: the Grassmann identities `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†` and the
duality identities `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ` of the Witt basis. -/
theorem section_2_witt (j k : Fin n) :
    (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).witt k +
        (complexEucGens (n + n)).witt k * (complexEucGens (n + n)).witt j = 0 ∧
      (complexEucGens (n + n)).wittDagger j * (complexEucGens (n + n)).wittDagger k +
        (complexEucGens (n + n)).wittDagger k * (complexEucGens (n + n)).wittDagger j = 0 ∧
      (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger k +
        (complexEucGens (n + n)).wittDagger k * (complexEucGens (n + n)).witt j = if j = k then 1 else 0 :=
  ⟨(complexEucGens (n + n)).witt_anticomm j k, (complexEucGens (n + n)).wittDagger_anticomm j k,
    (complexEucGens (n + n)).witt_mul_wittDagger_add j k⟩

/-- **[BDeSDeSS06, §2], p. 4**: `X = z − z†`, `∂_X = 2(∂_z† − ∂_z)`, `X| = (1/i)(z + z†)`,
`∂_{X|} = (2/i)(∂_z† + ∂_z)`. -/
theorem section_2_vectors :
    (𝒮).pos = (𝒮).hz - (𝒮).hzDagger ∧ (𝒮).dirac = (2 : ℂ) • ((𝒮).hDiracDagger - (𝒮).hDirac) ∧
      (𝒮).twistedPos = (-Complex.I) • ((𝒮).hz + (𝒮).hzDagger) ∧
      (𝒮).twistedDirac = (-2 * Complex.I) • ((𝒮).hDiracDagger + (𝒮).hDirac) :=
  ⟨(𝒮).pos_eq, (𝒮).dirac_eq, (𝒮).twistedPos_eq, (𝒮).twistedDirac_eq⟩

/-- **[BDeSDeSS06, §2], p. 5**: Hermitean monogenicity, `∂_X g = 0 = ∂_{X|} g` if and only if
`∂_z g = 0 = ∂_z† g`. -/
theorem section_2_monogenic (g : cliffordSmoothFun (n + n)) :
    (𝒮).dirac g = 0 ∧ (𝒮).twistedDirac g = 0 ↔ (𝒮).hDirac g = 0 ∧ (𝒮).hDiracDagger g = 0 :=
  dirac_twistedDirac_eq_zero_iff (S := smoothDiracWeylC (n + n)) g

/-- **(2.1)** [BDeSDeSS06, §2], p. 5: `Ũ(n) = {s ∈ Spin(2n) | ∃θ ≥ 0 : s̄I = e^{−iθ}I}`. -/
theorem equation_2_1 (s : EuclideanCliffordAlgebra (n + n)) :
    s ∈ unitarySpin n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ ∃ θ : ℝ, 0 ≤ θ ∧
      oneTmul (star s) * (complexEucGens (n + n)).hermIdem =
        Complex.exp (-(θ * Complex.I)) • (complexEucGens (n + n)).hermIdem :=
  Iff.rfl

/-- **[BDeSDeSS06, §2], p. 5**: `Iⱼ = 𝔣ⱼ𝔣ⱼ† = ½(1 − i eⱼe_{n+j})` are mutually commuting
idempotents with `Iⱼ† = Iⱼ`, and `I = I₁ ⋯ Iₙ` satisfies `I² = I`, `I† = I`. -/
theorem section_2_idempotent (j k : Fin n) :
    (complexEucGens (n + n)).wittIdem j = (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger j ∧
      (complexEucGens (n + n)).wittIdem j = (1 / 2 : ℂ) • (1 - Complex.I • ((complexEucGens (n + n)).G
        (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n j))) ∧
      (complexEucGens (n + n)).wittIdem j * (complexEucGens (n + n)).wittIdem j =
        (complexEucGens (n + n)).wittIdem j ∧
      Commute ((complexEucGens (n + n)).wittIdem j) ((complexEucGens (n + n)).wittIdem k) ∧
      complexCliffordConj (n + n) ((complexEucGens (n + n)).wittIdem j) = (complexEucGens (n + n)).wittIdem j ∧
      (complexEucGens (n + n)).hermIdem = (List.ofFn (complexEucGens (n + n)).wittIdem).prod ∧
      (complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).hermIdem = (complexEucGens (n + n)).hermIdem ∧
      complexCliffordConj (n + n) (complexEucGens (n + n)).hermIdem = (complexEucGens (n + n)).hermIdem :=
  ⟨rfl, CliffordGens.wittIdem_eq _ j, wittIdem_mul_self j, wittIdem_commute j k, complexCliffordConj_wittIdem j,
    rfl, (complexEucGens (n + n)).hermIdem_mul_hermIdem, complexCliffordConj_hermIdem⟩

/-- **[BDeSDeSS06, §2], p. 5**: `[∂_z, L(s)] = 0 = [∂_z†, L(s)]` for `s ∈ Ũ(n)`. -/
theorem section_2_invariance {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    (𝒮).hDirac * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDirac ∧
      (𝒮).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ = smoothSpinL ⟨s, hs.1⟩ * (𝒮).hDiracDagger :=
  ⟨hDirac_comm_smoothSpinL hs, hDiracDagger_comm_smoothSpinL hs⟩

/-! §3: the Hermitian Clifford–Hermite polynomials -/

/-- **(3.1)** [BDeSDeSS06, §3], pp. 5–6: `∂_z² = 0 = ∂_z†²`, `Δ = 4(∂_z∂_z† + ∂_z†∂_z)`, and the
Rodrigues formula `D_p(∂_z, ∂_z†) e^{−|z|²/2} = H_p e^{−|z|²/2}` for the four types
`D = ∂_z†Δᵖ, ∂_zΔᵖ, (∂_z∂_z†)Δᵖ, (∂_z†∂_z)Δᵖ`. -/
theorem equation_3_1 (p : ℕ) :
    ((𝒮).hDirac * (𝒮).hDirac = 0 ∧ (𝒮).hDiracDagger * (𝒮).hDiracDagger = 0 ∧
      (𝒮).laplacian = (4 : ℂ) • ((𝒮).hDirac * (𝒮).hDiracDagger + (𝒮).hDiracDagger * (𝒮).hDirac)) ∧
    ((𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₁ n p) ∧
    ((𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteOdd₂ n p) ∧
    ((𝒮).hDirac * (𝒮).hDiracDagger * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₁ n p) ∧
    ((𝒮).hDiracDagger * (𝒮).hDirac * (𝒮).laplacian ^ p) (gaussianMulC _ (smoothOneC (n + n))) =
      gaussianMulC _ (hCliffordHermiteEven₂ n p) :=
  ⟨⟨(𝒮).hDirac_mul_hDirac, (𝒮).hDiracDagger_mul_hDiracDagger, (𝒮).laplacian_eq⟩, hCliffordHermite_rodrigues p⟩

/-- **[BDeSDeSS06, §3], p. 6**: the four types in Laguerre form,
`H_{2p+1}^{(1)} = (−1)^{p−1} 2^{p−1} p! z L_pⁿ(½|z|²)`, `H_{2p+1}^{(2)} = (−1)^{p−1} 2^{p−1} p! z† L_pⁿ(½|z|²)`,
`H_{2p+2}^{(3)} = (−1)^{p−1} 2^{p−1} p! (β L_pⁿ − ½ z†z L_p^{n+1})`,
`H_{2p+2}^{(4)} = (−1)^{p−1} 2^{p−1} p! ((n − β) L_pⁿ − ½ z z† L_p^{n+1})`, with `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`
(`spinEuler`; printed `∑ⱼ 𝔣ⱼ𝔣ⱼ†`, *Errata*). -/
theorem section_3_laguerre (p : ℕ) :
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

/-- **[BDeSDeSS06, §3], p. 6**: `(H_{2p+1}^{(1)})† = H_{2p+1}^{(2)}`, `(H_{2p+2}^{(3)})† = H_{2p+2}^{(3)}`,
`(H_{2p+2}^{(4)})† = H_{2p+2}^{(4)}`. -/
theorem section_3_conjugation (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordDagger (n + n) (hCliffordHermiteOdd₁ n p ξ) = hCliffordHermiteOdd₂ n p ξ ∧
      cliffordDagger (n + n) (hCliffordHermiteEven₁ n p ξ) = hCliffordHermiteEven₁ n p ξ ∧
      cliffordDagger (n + n) (hCliffordHermiteEven₂ n p ξ) = hCliffordHermiteEven₂ n p ξ :=
  ⟨(cliffordDagger_odd p ξ).1, (cliffordDagger_even p ξ).1, (cliffordDagger_even p ξ).2⟩

/-- **[BDeSDeSS06, §3], p. 6**: the Gaussian weight, `|z|² = |z†|² = ∑ⱼ zⱼ zⱼᶜ = |X|² = r²`. -/
theorem section_3_gaussian (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    ∑ j, zAt ξ j * starRingEnd ℂ (zAt ξ j) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) :=
  sum_zAt_mul_conj ξ

/-- **[BDeSDeSS06, §3], pp. 6–7**: the orthogonality, for the pairs it holds for: the odd types for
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

/-! §4: the Hermitian Clifford–Hermite wavelet kernels -/

/-- **(4.1), (4.2)** [BDeSDeSS06, §4], p. 7: the mother wavelets `ψ_{2p+1}^{(1)} = ∂_z†Δᵖ e^{−|z|²/2}
= e^{−|z|²/2} H_{2p+1}^{(1)}`, …, `ψ_{2p+2}^{(4)} = (∂_z†∂_z)Δᵖ e^{−|z|²/2} = e^{−|z|²/2} H_{2p+2}^{(4)}`, and
`ψ_{2p+1}^{(1)} = 4ᵖ ∂_z†(∂_z∂_z†)ᵖ e^{−|z|²/2}`. -/
theorem equation_4_1_4_2 (p : ℕ) :
    (hchWavelet₁ n p = ((schwartzDiracWeyl (n + n)).hDiracDagger *
        (schwartzDiracWeyl (n + n)).laplacian ^ p) (gaussianC (n + n)) ∧
      toSmoothC (hchWavelet₁ n p) = gaussianMulC _ (hCliffordHermiteOdd₁ n p) ∧
      toSmoothC (hchWavelet₂ n p) = gaussianMulC _ (hCliffordHermiteOdd₂ n p) ∧
      toSmoothC (hchWavelet₃ n p) = gaussianMulC _ (hCliffordHermiteEven₁ n p) ∧
      toSmoothC (hchWavelet₄ n p) = gaussianMulC _ (hCliffordHermiteEven₂ n p)) ∧
    hchWavelet₁ n p = ((4 : ℂ) ^ p) • ((schwartzDiracWeyl (n + n)).hDiracDagger *
        ((schwartzDiracWeyl (n + n)).hDirac * (schwartzDiracWeyl (n + n)).hDiracDagger) ^ p) (gaussianC (n + n)) :=
  ⟨⟨rfl, toSmoothC_hchWavelet p⟩, (hchWavelet_eq_four_pow p).1⟩

/-- **[BDeSDeSS06, §4], p. 7**: `ψ_{2p+1}^{(1)}` is integrable and square integrable, and has zero
momentum `∫ ψ_{2p+1}^{(1)} dV = 0`: `H_{2p+1}^{(1)} = (−1)ᵖ(−½z)H̃_{2p}`, `H̃_{2p}` a scalar polynomial in
`r²`, and `∫_{S^{2n−1}} Ξ dS = 0`. -/
theorem section_4_zero_momentum (p : ℕ) :
    Integrable (hchWavelet₁ n p : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) ∧
      MemLp (hchWavelet₁ n p : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) 2 ∧
      ∫ x, hchWavelet₁ n p x = 0 ∧
      hCliffordHermiteOdd₁ n p = ((-1 : ℂ) ^ p * (-1 / 2)) • (𝒮).hz (hTildeFun n p) ∧
      ∫ η : unitSphere (n + n), coordOf ((complexEucGens (n + n)).hvec
        (zAt (η : EuclideanSpace ℝ (Fin (n + n))))) ∂sphereMeasure (n + n) = 0 :=
  ⟨(hchWavelet₁ n p).integrable, (hchWavelet₁ n p).memLp 2, (integral_hchWavelet p).1,
    (odd_eq_hTildeFun p).1, integral_sphere_hvec⟩

/-- **[BDeSDeSS06, §4], pp. 7–8**: `H_{2p+1}^{(1)}` and `1` are orthogonal for any radial weight,
`∫ φ(|X|) H_{2p+1}^{(1)}(X) dV(X) = 0`. -/
theorem section_4_radial_weight (φ : ℝ → ℂ) (p : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin (n + n)), φ ‖x‖ • hCliffordHermiteOdd₁ n p x = 0 :=
  integral_radial_smul_hCliffordHermiteOdd₁ φ p

/-- **[BDeSDeSS06, §4], p. 8**: the vanishing moments, `∫ e^{−|z|²/2} P_q† H_{2p+1}^{(1)} dV = 0` and
`∫ P_q† ψ_{2p+1}^{(1)} dV = 0` for every polynomial `P_q` of degree `q < 2p + 1`. -/
theorem section_4_vanishing_moments (p : ℕ) {f : cliffordSmoothFun (n + n)} {q : ℕ} (hf : PolyLE f q)
    (hq : q < 2 * p + 1) :
    gaussPair f (hCliffordHermiteOdd₁ n p) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (f x)) (hchWavelet₁ n p x) = 0 :=
  ⟨gaussPair_odd₁_eq_zero hf hq, (integral_hchWavelet_moments p hf).1 hq⟩

/-- **[BDeSDeSS06, §4], p. 8**: the moments `(z†z)ᵗ`, `(z z†)ᵗ`, `z(z†z)ˢ`, `z†(z z†)ˢ` vanish against
`ψ_{2p+1}^{(1)}` for `s < p`, `t ≤ p`. -/
theorem section_4_moments_list (p : ℕ) {t s : ℕ} (ht : t ≤ p) (hs : s < p) :
    ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZdZ n t x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) (momentZZd n t x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hz (momentZdZ n s) x)) (hchWavelet₁ n p x) = 0 ∧
      ∫ x, cliffordCoordMul (cliffordDagger (n + n) ((𝒮).hzDagger (momentZZd n s) x)) (hchWavelet₁ n p x) = 0 :=
  have h := (integral_hchWavelet_moments_list (n := n) p).1 t ht s hs
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **[BDeSDeSS06, §4], p. 8**: the Fourier transform in the Hermitean variables, `⟨U, X⟩ = 2 Re(w, z)`
and `iⁿ/(4π)ⁿ · (−2i)ⁿ = (2π)^{−n}` (`dz ∧ dz† = (−2i)ⁿ dV(X)`), and the rules
`F[∂_z f] = (i/2) w† F[f]`, `F[∂_z† f] = (i/2) w F[f]` (pp. 8–9). -/
theorem section_4_fourier (u x : EuclideanSpace ℝ (Fin (n + n))) :
    (2 * ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (zAt u j) * zAt x j).re = inner ℝ u x ∧
      Complex.I ^ n / (4 * (Real.pi : ℂ)) ^ n * (-2 * Complex.I) ^ n = 1 / (2 * (Real.pi : ℂ)) ^ n) ∧
    (schwartzDiracWeylFourier (n + n)).F * (schwartzDiracWeyl (n + n)).hDirac =
        (Complex.I / 2) • ((schwartzDiracWeyl (n + n)).hzDagger * (schwartzDiracWeylFourier (n + n)).F) ∧
      (schwartzDiracWeylFourier (n + n)).F * (schwartzDiracWeyl (n + n)).hDiracDagger =
        (Complex.I / 2) • ((schwartzDiracWeyl (n + n)).hz * (schwartzDiracWeylFourier (n + n)).F) :=
  ⟨⟨re_sum_conj_zAt_mul_zAt u x, fourier_hermitean_constant⟩, (schwartzDiracWeylFourier (n + n)).F_hDirac,
    (schwartzDiracWeylFourier (n + n)).F_hDiracDagger⟩

/-- **(4.3)** [BDeSDeSS06, §4], p. 9: `F[ψ_{2p+1}^{(1)}](w) = (−1)ᵖ (i/2) w |w|^{2p} e^{−|w|²/2}`. -/
theorem equation_4_3 (hn : 0 < n) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    unitaryFourier _ _ (hchWavelet₁ n p) ξ =
      ((-1 : ℂ) ^ p * (Complex.I / 2) * (((‖ξ‖ ^ 2) ^ p * Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ)) •
        coordOf ((complexEucGens (n + n)).hvec (zAt ξ)) :=
  (unitaryFourier_hchWavelet hn p ξ).1

/-- **[BDeSDeSS06, §4], p. 9**: for `s ∈ Ũ(n)` the `h`-transformation `h(s)[a] = s a s̄` maps
`ℂΛₙ ∩ ℂ_{2n}^{(1)}` and `ℂΛₙ† ∩ ℂ_{2n}^{(1)}` to themselves: `s z s̄ = ∑ aⱼ 𝔣ⱼ`, `s z† s̄ = ∑ bⱼ 𝔣ⱼ†`. -/
theorem section_4_h_transformation {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (w : Fin n → ℂ) :
    (∃ a : Fin n → ℂ, oneTmul s * (complexEucGens (n + n)).hvec w * oneTmul (star s) =
      ∑ j, a j • (complexEucGens (n + n)).witt j) ∧
    ∃ b : Fin n → ℂ, oneTmul s * (complexEucGens (n + n)).hvecDagger w * oneTmul (star s) =
      ∑ j, b j • (complexEucGens (n + n)).wittDagger j :=
  ⟨exists_conj_hvec_eq hs w, exists_conj_hvecDagger_eq hs w⟩

/-- **(4.4)** [BDeSDeSS06, §4], p. 9: the wavelet kernels `a^{−n} s ψ(s̄ (X − B) s/a) s̄`, `s ∈ Ũ(n)`,
are `ψ^{a,b}`, with `F[ψ^{a,b,s}](u) = aⁿ e^{−i⟨B,u⟩} F[ψ](au)` in the unnormalized transform
`cliffordHat`. -/
theorem equation_4_4 {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) (p : ℕ) {a : ℝ}
    (ha : 0 < a) (b u : EuclideanSpace ℝ (Fin (n + n))) :
    cliffordWaveletFamily (smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) a b =
      cliffordWaveletFamily (hchWavelet₁ n p : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) a b ∧
    cliffordHat (cliffordWaveletFamily (smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) a b) u =
      (a ^ (((n + n : ℕ) : ℝ) / 2)) • (Complex.exp (-(Complex.I * inner ℝ b u)) •
        cliffordHat (hchWavelet₁ n p : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) (a • u)) :=
  have h := (cliffordWaveletFamily_smoothSpinH_hchWavelet₁ hs p a b 0).1
  ⟨h, h ▸ (cliffordHat_cliffordWaveletFamily _ ha b u).2⟩

/-! §5: the Hermitian Clifford–Hermite CWT -/

/-- **(5.1)** [BDeSDeSS06, §5], p. 10: `G(a, b, s) = ∫ (ψ^{a,b,s})† g dV` is, for `s ∈ Ũ(n)`, the
transform `T_{(1)}[g](a, b)` of [BDeSDeSS08b]. -/
theorem equation_5_1 {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) (p : ℕ) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin (n + n))) (g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) :
    cliffordWaveletTransform (smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) g a b =
      cliffordWaveletTransform (hchWavelet₁ n p : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) g a b :=
  (cliffordWaveletFamily_smoothSpinH_hchWavelet₁ hs p a b g).2

/-- **(5.2)** [BDeSDeSS06, §5], p. 10: the transform in frequency space,
`G(a, b, s) = (−1)^{p+1} (i/2) a^{n+2p+1} ∫ e^{2i Re(w,b)} |w|^{2p} e^{−a²|w|²/2} w† F[g] dV(U)`. -/
theorem equation_5_2 (hn : 0 < n) {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) (p : ℕ)
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin (n + n))) (g : CliffordSchwartz (n + n)) :
    cliffordWaveletTransform (smoothSpinH ⟨s, hs.1⟩ (toSmoothC (hchWavelet₁ n p)) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) g a b =
      ((-1 : ℂ) ^ (p + 1) * (Complex.I / 2) * (a ^ (n + 2 * p + 1) : ℝ)) • ∫ u,
        Complex.exp (Complex.I * inner ℝ b u) • ((((‖u‖ ^ 2) ^ p * Real.exp (-(a ^ 2 * ‖u‖ ^ 2) / 2)) : ℝ) : ℂ) •
          cliffordCoordMul (coordOf ((complexEucGens (n + n)).hvecDagger (zAt u))) (unitaryFourier _ _ g u) :=
  (equation_5_1 hs p a b g).trans (hchCWT_frequency hn p ha b g).1

/-- **[BDeSDeSS06, §5], p. 11**: the admissibility kernel, `∫₀^∞ F[ψ](aw)(F[ψ](aw))† da/a =
(2p)!/8 Ψ_h^−(w)`, converging, Clifford-valued (`Ψ_h^− = w w†/|w|²`), and the radial integral of the
admissibility constant `C = (2π)^{2n} ∫_{ℝ^{2n}} ¼ |w|^{4p−2n+2} e^{−|w|²} dV = (2π)^{2n} (2p)!/8 a_{2n}`. -/
theorem section_5_admissibility (hn : 0 < n) (p : ℕ) {ξ : EuclideanSpace ℝ (Fin (n + n))} (hξ : ξ ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))
        (cliffordDagger (n + n) (unitaryFourier _ _ (hchWavelet₁ n p) (a • ξ))) =
      (((2 * p).factorial / 8 : ℝ) : ℂ) • coordOf (psiMinus ξ) ∧
    (2 * Real.pi) ^ (2 * n) * ∫ w : EuclideanPoint (n + n), (1 / 4 : ℝ) *
        (euclideanNorm w ^ (4 * p + 2) / euclideanNorm w ^ (2 * n)) * Real.exp (-euclideanNorm w ^ 2) =
      (2 * Real.pi) ^ (2 * n) * ((2 * p).factorial / 8) * sphereArea (n + n) :=
  ⟨(hchWavelet_admissibility_odd hn p hξ).2, by rw [integral_admissibility_hchWavelet₁ hn p, mul_assoc]⟩

/-- **[BDeSDeSS06, §5], the isometry as corrected in [BDeSDeSS08b, (5.5)]**: on `ℋ⁻ = ℙ_h^−[L²]`,
`[T_{(1)}h, T_{(1)}g] = (2π)^{2n}(2p)!/8 ⟨h, g⟩` for every `h ∈ L²`. -/
theorem section_5_parseval (hn : 0 < n) (p : ℕ)
    (h g : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    pMinus (hTildeC n) g = g →
      ∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₁ n p) h q.1 q.2)
          (cliffordWaveletTransform (hchWavelet₁ n p) g q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1 =
        ((2 * Real.pi) ^ (n + n) * (2 * p).factorial / 8 : ℝ) •
          ∫ x, cliffordPairingC (n + n) ((h : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
            ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x) :=
  (hchCWT_parseval hn p h g).1

/-! Errata -/

/-- **[BDeSDeSS06, §3], p. 6, as printed, is false** for `n ≥ 1`: with "`β` the Clifford number
`∑ⱼ 𝔣ⱼ𝔣ⱼ†`" the Laguerre forms `H_{2p+2}^{(3)} = (−1)^{p−1}2^{p−1}p!(β L_pⁿ − ½ z†z L_p^{n+1})` and
`H_{2p+2}^{(4)} = (−1)^{p−1}2^{p−1}p!((n − β) L_pⁿ − ½ z z† L_p^{n+1})` fail already for `p = 0`
(`H_2^{(3)} = −½(∑ⱼ 𝔣ⱼ†𝔣ⱼ − ½z†z)`); they hold with `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` (`section_3_laguerre`). -/
theorem section_3_beta_printed (hn : 0 < n) :
    (¬ ∀ p : ℕ, hCliffordHermiteEven₁ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      ((∑ j, (𝒮).witt j * (𝒮).wittDagger j) ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hz ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n)))))) ∧
    (¬ ∀ p : ℕ, hCliffordHermiteEven₂ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - ∑ j, (𝒮).witt j * (𝒮).wittDagger j)
          ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n)))))) :=
  not_hCliffordHermiteEven_sum_witt_mul_wittDagger hn

/-- **[BDeSDeSS06, §3], p. 6, as printed, is false** for `n ≥ 2`: "for arbitrary degrees `k, ℓ` and
indices `i, j = 1, 2, 3, 4`, `∫ e^{−|z|²/2} (H_k^{(i)})† H_ℓ^{(j)} dV = 0`, `i ≠ j`" fails for the even
types of different type and the same degree, `⟨H_2^{(3)}, H_2^{(4)}⟩ ≠ 0` (as in [BDeSDeSS07,
Proposition 4.6]). -/
theorem section_3_orthogonality_printed (hn : 2 ≤ n) :
    ¬ ∀ p q : ℕ, ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) • cliffordCoordMul
      (cliffordDagger (n + n) (hCliffordHermiteEven₁ n p ξ)) (hCliffordHermiteEven₂ n q ξ) = 0 :=
  fun h => gaussPair_even₁_zero_even₂_zero_ne_zero hn (h 0 0)

/-- **[BDeSDeSS06, §5], pp. 10–11, as printed, is false** for `n ≥ 1`: "the Parseval formula
`⟨G₁, G₂⟩ = ⟨g₁, g₂⟩`", `⟨G₁, G₂⟩ = C^{−1} ∫∫∫ [G₁†G₂]₀ a^{−(2n+1)} da dB ds`, `⟨g₁, g₂⟩ = ∫ [g₁†g₂]₀ dV`,
for all `g₁, g₂ ∈ L²(ℝ^{2n})` fails for every constant `C`: the transform vanishes on
`ℋ⁺ = ℙ_h^+[L²] ≠ 0` (`F[ψ](w) ∈ ℂ w` and `w†Ψ_h^+ = 0`). The faulty step is the last one of p. 10,
`[F[g₁]† F[ψ] F[ψ]† F[g₂]]₀ = [F[ψ] F[ψ]†]₀ [F[g₁]†F[g₂]]₀`, the kernel `F[ψ]F[ψ]†` being
Clifford-valued (`section_5_admissibility`); the isometry holds on `ℋ⁻` (`section_5_parseval`). -/
theorem section_5_parseval_printed (hn : 0 < n) (p : ℕ) (C : ℝ) :
    ¬ ∀ g₁ g₂ : Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))),
      C⁻¹ • (∫ q, cliffordPairingC (n + n) (cliffordWaveletTransform (hchWavelet₁ n p) g₁ q.1 q.2)
        (cliffordWaveletTransform (hchWavelet₁ n p) g₂ q.1 q.2) ∂cliffordWaveletMeasure (n + n) 1) ∅ =
      (∫ x, cliffordPairingC (n + n) ((g₁ : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)
        ((g₂ : EuclideanSpace ℝ (Fin (n + n)) → CliffordCoordVec (n + n)) x)) ∅ :=
  not_forall_parseval_hchCWT hn p C

end CliffordAnalysis.BDeSDeSS06
