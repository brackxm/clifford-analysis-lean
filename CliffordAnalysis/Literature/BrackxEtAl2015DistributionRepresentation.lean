/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HarmonicPotentialLower
public import ClassicalAnalysis.PotentialTheory.HilbertDiracLogFundamental
public import ClassicalAnalysis.HalfSpace.LineHyperfunction

/-!
# [BDeBDeS15]: Representation of distributions by harmonic and monogenic potentials

F. Brackx, H. De Bie and H. De Schepper, "Representation of distributions by harmonic and
monogenic potentials in Euclidean space," *Advances in Applied Clifford Algebras* **25** (2015),
no. 1, 31–52, doi:10.1007/s00006-014-0478-9, Zbl 1336.46036, arXiv:1403.7891.  Read in the
authors' PDF (22 pages, numbered 1–22, whose pages the docstrings give), born digital, checked
against the rendered pages where the text layer loses the bars of `ē₀`, `D̄`.  §1, pp. 1–3:
hyperfunctions on the line, (1.1)–(1.3).  §2, pp. 3–8: Clifford analysis, `T*_λ`, `U*_λ`,
(2.1)–(2.8), Propositions 2.1–2.2.  §3, pp. 8–15: the potentials of [BDeBDeS14] in the lower half
space, Remark 3.1, Lemma 3.1.  §4, pp. 16–18: the representations of `∂ⁿδ`, `∂ⁿH`, (4.1), (4.2),
Remarks 4.1–4.2.  §5, pp. 18–21: the representations of `∂^{−n}δ`, `∂^{−n}H`, (5.1)–(5.4),
Remarks 5.1–5.2.

The setting is that of [BDeBDeS14] (`Literature/BrackxEtAl2014HarmonicMonogenicPotentials.lean`):
`ℝ_{0,m+1}` is `EuclideanCliffordAlgebra (m + 1)`, `ē₀ = −e₀` (`conjGenZero`), points `(x̲, x₀)`,
`D = ½(∂_{x₀} + ē₀∂)`, `D̄ = ½(∂_{x₀} − ē₀∂)`, `∂ = ∑ⱼ eⱼ∂ⱼ`; the potentials of the upper half
space are `chainKernel m k X` (`A_k`: `X = a`, `B_k`: `b`, `C_k = ½A_k + ½ē₀B_k`: `c`) with
boundary values `a⁺_k = chainDist m k 0 a`, `b⁺_k`, `c⁺_k`, read on the Fourier side for
`k + 1 < m`; `δ = a_{−1}`, `H = b_{−1}`.  The potentials of the lower half space are
`chainKernelLower m k X` (`Hardy/HarmonicPotentialLower.lean`), `C⁻(k, X)(x̲, x₀) =
(−1)ᵏC(k, X̃)(x̲, −x₀)` with `X̃` the image of `X` under `h ↦ −h`: the monogenic potentials of
`ℝ₋^{m+1}` decaying as `x₀ → −∞`, `A⁻_k(x̲, x₀) = (−1)ᵏA_k(x̲, −x₀)`, `B⁻_k(x̲, x₀) =
(−1)^{k+1}B_k(x̲, −x₀)` (scalar coordinates `chainKernelALower`, `chainKernelBLower`), with
boundary values `a⁻_k`, `b⁻_k`, `c⁻_k` = `chainDistLower m k 0 X`.  `∂ⁿ` on distributions is the
iterate of `−∂` up to the sign `(−1)ⁿ`; `T ↔ (F, G)` is `IsMonogenicJump m T F G`.

Where the formal statement departs from the paper:

* the limits `x₀ → 0±` are limits of `∫ ℓ(C(x̲, x₀))φ(x̲) dx̲` for every `ℓ` and Schwartz `φ`;
  `T ↔ (F, G)` requires both limits to exist (`IsMonogenicJump`); convolutions are genuine;
* the potentials are those of the chain, `k + 1 < m`; the "exceptional values" of §3.6, where
  `a⁺_{m+2j−1} = ∓F_{m+2j}`, `E_{m+2j}`, are beyond it (the convolutions defining `A_k` for
  `k + 1 ≥ m` do not exist) and are not stated;
* the paper's lower potentials are its closed forms of §§3.3–3.5 at `x₀ < 0` and, from
  `k = 3` on, the recursion of §3.6 with the factor `(−1)^m`; for odd `m` they are the monogenic
  potentials `C⁻_k` (`section_3_3_formula_odd`, `section_3_6_recursion`), and the paper's results
  for odd `m` are stated on them; for even `m` they are the even reflections `C_k(x̲, −x₀)`, which
  are not monogenic (errata);
* (4.2), §§4.2–4.3, (5.1), (5.4), §5.3 write `e₀C`, `ē₀C` with the constant on the left, which does
  not preserve monogenicity; the jumps are stated as printed, the pairs refuted, and the
  representations stated with the constant on the right (`C ē₀`);
* (2.3), (2.6) and the definitions of `∂^μH`, `^μH` are definitions: (2.3) is stated through the
  symbol of its kernel, (2.4)–(2.5), (2.7)–(2.8) for the chain's boundary values in their printed
  `T*`, `U*` forms with the properties that make them kernels and fundamental solutions;
* in Remark 4.2, `(−Δ)^{ℓ−1/2}` is the Fourier multiplier `(2π|ξ|)^{2ℓ−1}`.

Not stated: §1's history; the statements that `C_{−1}`, the downstream `C_{−k−1}` and Green's
function `A₀` are monogenic (harmonic) across `ℝᵐ ∖ {0}`, which the library states in each half space
(`section_3_1`, `section_3_2_downstream`, `section_3_3_green`) and not for a function on
`ℝ^{m+1} ∖ {0}`; the `Fp 1/r^{m+1}` form of Remark 4.1 (in [BDeS05]'s key) and Remark 5.1 (iii); the double-factorial forms of the boundary values of §§3.2, 3.6 (recalled
from [BDeBDeS14]); the pointwise limits `x̲ → 0` at `x₀ ≠ 0` of §3 (elementary from the closed
forms); the `₂F₁` form of `A₂` (recalled); the remarks that the representations are the
Plemelj–Sokhotski formulae and the counterparts of (1.1)–(1.3) (commentary); "a similar remark
applies" at the ends of §§5.2–5.3.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in the
sources lists them with the corrected forms.

This file is [BDeBDeS15]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology ClassicalAnalysis Set
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace Laplacian LineDeriv

namespace CliffordAnalysis.BDeBDeS15

/-! ### §1: hyperfunctions on the line -/

/-- **[BDeBDeS15, (1.1)], p. 2**: `Y(x) ↔ (−(1/2πi)ln(−z), −(1/2πi)ln(−z))`: the limits `y → 0±`
of `∫ −(1/2πi)ln(−(x + iy))φ(x) dx` exist and differ by `⟨Y, φ⟩`, `ln` cut along the negative
real axis. -/
theorem formula_1_1 (φ : 𝓢(ℝ, ℂ)) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : ℝ, (-(1 / (2 * Real.pi * Complex.I)) *
        Complex.log (-((x : ℂ) + y * Complex.I))) * φ x) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : ℝ, (-(1 / (2 * Real.pi * Complex.I)) *
        Complex.log (-((x : ℂ) - y * Complex.I))) * φ x) (𝓝[>] 0) (𝓝 L₂) ∧
      ∫ x : ℝ, (if 0 < x then (1 : ℂ) else 0) * φ x = L₁ - L₂ :=
  hyperfunction_heaviside φ

/-- **[BDeBDeS15, (1.2)], p. 2**: `δ(x) ↔ (−(1/2πi)(1/z), −(1/2πi)(1/z))`. -/
theorem formula_1_2 (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : EuclideanSpace ℝ (Fin 1), (-(1 / (2 * Real.pi * Complex.I)) *
        ((x 0 : ℂ) + y * Complex.I)⁻¹) * φ x) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : EuclideanSpace ℝ (Fin 1), (-(1 / (2 * Real.pi * Complex.I)) *
        ((x 0 : ℂ) - y * Complex.I)⁻¹) * φ x) (𝓝[>] 0) (𝓝 L₂) ∧
      φ 0 = L₁ - L₂ :=
  hyperfunction_delta φ

/-- **[BDeBDeS15, (1.3)], p. 2**: `−(1/π)Pv(1/x) ↔ (−(1/2π)(1/z), (1/2π)(1/z))`, `Pv 1/x = U*_{−1}`. -/
theorem formula_1_3 (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : EuclideanSpace ℝ (Fin 1), (-(1 / (2 * Real.pi)) *
        ((x 0 : ℂ) + y * Complex.I)⁻¹) * φ x) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : EuclideanSpace ℝ (Fin 1), ((1 / (2 * Real.pi)) *
        ((x 0 : ℂ) - y * Complex.I)⁻¹) * φ x) (𝓝[>] 0) (𝓝 L₂) ∧
      -(1 / Real.pi) * pvInvLine φ = L₁ - L₂ :=
  hyperfunction_pv φ

/-! ### §2: Clifford analysis, `T*_λ`, `U*_λ` and the powers of `∂` -/

/-- **[BDeBDeS15, (2.1)], p. 5**: `T*_{−m−2l} = π^{m/2−l}/(2^{2l}Γ(m/2 + l))(−Δ)ˡδ`, as convolution
kernels. -/
theorem formula_2_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (tStar V (-(Module.finrank ℝ V : ℂ) - 2 * l)) f y =
      ((Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l) * Real.Gamma (Module.finrank ℝ V / 2 + l)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] f) y) :=
  temperedConvolve_tStar_neg_sub_two_mul l f y

/-- **[BDeBDeS15, (2.2)], p. 5**: `U*_{−m−2l−1} = −π^{m/2−l}/(2^{2l+1}Γ(m/2 + l + 1))∂^{2l+1}δ`, as
convolution kernels, in the direction `v`. -/
theorem formula_2_2 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    (l : ℕ) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (uStar V v (-(Module.finrank ℝ V : ℂ) - 2 * l - 1)) f y =
      -(((Real.pi ^ ((Module.finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * l + 1) * Real.Gamma (Module.finrank ℝ V / 2 + l + 1)) : ℝ) : ℂ) *
        ((-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (∂_{v} f)) y)) :=
  temperedConvolve_uStar_neg_sub_two_mul_sub_one l v f y

/-- **[BDeBDeS15, (2.3)], p. 6**: the kernel `∂^μδ = z⁺_μ a_μ T*_{−m−μ} − z⁻_μ b_μ U*_{−m−μ}`,
`z^±_μ = (1 ± e^{iπμ})/2`, `a_μ = 2^μΓ((m + μ)/2)/π^{(m−μ)/2}`, `b_μ = 2^μΓ((m + μ + 1)/2)/
π^{(m−μ+1)/2}`, of the complex power `∂^μ`: its scalar part has the symbol `z⁺_μ(2π|ξ|)^μ`, its
vector part `iz⁻_μ(2π|ξ|)^μ⟨ω, v⟩`, `Re μ > −m`. -/
theorem formula_2_3 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {μ : ℂ} (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) (v : V) (f : 𝓢(V, ℂ)) (y : V) :
    temperedConvolve (diracPowScalar V μ) f y =
        𝓕⁻ (fun ξ => zPlus μ * ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) ^ μ * 𝓕 f ξ) y ∧
      temperedConvolve (diracPowVector V v μ) f y =
        𝓕⁻ (fun ξ => Complex.I * zMinus μ * ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) ^ μ *
          ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) * 𝓕 f ξ) y :=
  ⟨temperedConvolve_diracPowScalar hμ f y, temperedConvolve_diracPowVector v hμ f y⟩

/-- **[BDeBDeS15, (2.4)], p. 6**: `∂^{2k}δ = 2^{2k}Γ((m + 2k)/2)/π^{(m−2k)/2} T*_{−m−2k}`, the
boundary value `a_{−2k−1} = (−∂)^{2k}δ`. -/
theorem formula_2_4_even {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[2 * k]
        (chainDist m (-1) 0 ChainCoeff.a) = chainDist m (-2 * k - 1) 0 ChainCoeff.a ∧
      chainDistA (m := m) (-2 * k - 1) 0 = ((2 ^ (2 * k) * Real.Gamma (((m : ℝ) + 2 * k) / 2) /
        Real.pi ^ (((m : ℝ) - 2 * k) / 2) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 2 * k) :=
  ⟨(iterate_neg_chainDiracDist_two_mul hm k).1, chainDistA_neg_two_mul_sub_one hm k⟩

/-- **[BDeBDeS15, (2.4)], p. 6**: `∂^{2k+1}δ = −2^{2k+1}Γ((m + 2k + 2)/2)/π^{(m−2k)/2}
U*_{−m−2k−1}`: `(−∂)^{2k+1}δ = b_{−2k−2}`, in each coordinate. -/
theorem formula_2_4_odd {m : ℕ} (hm : 0 < m) (k : ℕ) (j : Fin m) :
    (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[2 * k + 1]
        (chainDist m (-1) 0 ChainCoeff.a) = chainDist m (-2 * k - 2) 0 ChainCoeff.b ∧
      chainDistB (m := m) (-2 * k - 2) 0 j = ((2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) + 2 * k + 2) / 2) / Real.pi ^ (((m : ℝ) - 2 * k) / 2) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * k - 1) :=
  ⟨(iterate_neg_chainDiracDist_two_mul_add_one hm k).1, chainDistB_neg_two_mul_sub_two hm k j⟩

/-- **[BDeBDeS15, (2.5)], p. 6**: `∂^{−2k}δ = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2} T*_{−m+2k}` is a
fundamental solution of `∂^{2k}`: it is `a_{2k−1}`, `(−∂)^{2k}a_{2k−1} = δ`, `2k < m`. -/
theorem formula_2_5_even {m : ℕ} (k : ℕ) (hk : 2 * k < m) :
    (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[2 * k]
        (chainDist m (2 * k - 1) 0 ChainCoeff.a) = chainDist m (-1) 0 ChainCoeff.a ∧
      chainDistA (m := m) (2 * k - 1) 0 = ((1 / 2 ^ (2 * k) * Real.Gamma (((m : ℝ) - 2 * k) / 2) /
        Real.pi ^ (((m : ℝ) + 2 * k) / 2) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k) :=
  ⟨(iterate_neg_chainDiracDist_two_mul_sub_one k hk).1, chainDistA_two_mul_sub_one k hk⟩

/-- **[BDeBDeS15, (2.5)], p. 6**: `∂^{−2k−1}δ = −2^{−2k−1}Γ((m − 2k)/2)/π^{(m+2k+2)/2}
U*_{−m+2k+1}` (printed with `k + 1` for `k`) is a fundamental solution of `∂^{2k+1}`: it is
`−b_{2k}`, `(−∂)^{2k+1}b_{2k} = δ`, `2k + 1 < m`. -/
theorem formula_2_5_odd {m : ℕ} (k : ℕ) (hk : 2 * k + 1 < m) (j : Fin m) :
    (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[2 * k + 1]
        (chainDist m (2 * k) 0 ChainCoeff.b) = chainDist m (-1) 0 ChainCoeff.a ∧
      chainDistB (m := m) (2 * k) 0 j = ((1 / 2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) - 2 * k) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 2) / 2) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k + 1) :=
  ⟨(iterate_neg_chainDiracDist_two_mul_add_one' k hk).1, chainDistB_two_mul k hk j⟩

/-- **[BDeBDeS15, Proposition 2.1], pp. 6–7**: for even `m = 2(j + 1)`,
`E_{m+2i} = (p_{2i} ln r + q_{2i})T*_{2i}` is the fundamental solution of `∂^{m+2i} = (−Δ)^{m/2+i}`. -/
theorem proposition_2_1_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {j : ℕ} (hm : Module.finrank ℝ V = 2 * (j + 1)) (i : ℕ) (φ : 𝓢(V, ℂ)) :
    pEven (Module.finrank ℝ V) i * (radialNormalizer V (2 * i) * ∫ x, (‖x‖ : ℂ) ^ (2 * i : ℂ) *
        Complex.log ‖x‖ * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ) x) +
      qEven (Module.finrank ℝ V) i * tStar V (2 * i) ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ) =
        φ 0 :=
  fundamental_even_dim_log hm i _ φ

/-- **[BDeBDeS15, Proposition 2.1], pp. 6–7**: for even `m`, `E_{m+2i+1} = (p_{2i+1} ln r +
q_{2i+1})U*_{2i+1}` is the fundamental solution of `∂^{m+2i+1}`, the scalar part of `∂E`. -/
theorem proposition_2_1_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {j : ℕ}
    (hm : Module.finrank ℝ V = 2 * (j + 1)) (i : ℕ) (φ : 𝓢(V, ℂ)) :
    pOdd (Module.finrank ℝ V) i * (radialNormalizer V (2 * i + 1 + 1) * ∑ l, ∫ x,
        (‖x‖ : ℂ) ^ (2 * i + 1 : ℂ) * Complex.log ‖x‖ * (((⟪x, b l⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          (∂_{b l} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ)) x)) +
      qOdd (Module.finrank ℝ V) i * ∑ l, uStar V (b l) (2 * i + 1)
        (∂_{b l} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[i + 1 + j] φ)) = φ 0 :=
  fundamental_even_dim_log_odd b hm i _ φ

/-- **[BDeBDeS15, Proposition 2.1], p. 7**: the constants satisfy `p_{2j+2} = p_{2j+1}/(2j + 2)`,
`q_{2j+2} = (q_{2j+1} − p_{2j+1}/(2j + 2))/(2j + 2)`, `p_{2j+1} = −p_{2j}/(2π)`,
`q_{2j+1} = −(q_{2j} − p_{2j}/(m + 2j))/(2π)`, with `p₀ = −1/(2^{m−1}π^m)`, `q₀ = 0`. -/
theorem proposition_2_1_constants (m j : ℕ) :
    (pEven m (j + 1) = pOdd m j / (2 * (j + 1 : ℕ)) ∧
      qEven m (j + 1) = (qOdd m j - pOdd m j / (2 * (j + 1 : ℕ))) / (2 * (j + 1 : ℕ))) ∧
    (pOdd m j = -(1 / (2 * Real.pi)) * pEven m j ∧
      qOdd m j = -(1 / (2 * Real.pi)) * (qEven m j - pEven m j / ((m : ℂ) + 2 * j))) ∧
    (pEven m 0 = -1 / (2 ^ (m - 1) * (Real.pi : ℂ) ^ m) ∧ qEven m 0 = 0) :=
  ⟨pEven_qEven_succ m j, pOdd_qOdd m j, pEven_zero_qEven_zero m⟩

/-- **[BDeBDeS15, §2], p. 7**: `∂^μH = ∂^μδ ∗ H = z⁻_μ a_μ T*_{−m−μ} − z⁺_μ b_μ U*_{−m−μ}`, the
scalar part `−∑ᵢ H_{bᵢ} ∗ (∂^μ)_{bᵢ}` and the vector part `H_v ∗ (∂^μ)_scalar`, genuine
convolutions, `Re μ > −m`. -/
theorem section_2_hilbert_power {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (v : V) {μ : ℂ}
    (hμ : -(Module.finrank ℝ V : ℝ) < μ.re) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i))
        (fun i => diracPowVector V (b i) μ)
        ((-(zMinus μ * powConstA V μ)) • tStar V (-Module.finrank ℝ V - μ)) ∧
      IsTemperedConvolution (hilbertKernelStar V v) (diracPowScalar V μ)
        ((-(zPlus μ * powConstB V μ)) • uStar V v (-Module.finrank ℝ V - μ)) :=
  ⟨isTemperedConvolutionSum_hilbertKernelStar_diracPowVector b hμ,
    isTemperedConvolution_hilbertKernelStar_diracPowScalar v hμ⟩

/-- **[BDeBDeS15, (2.7)], p. 7**: `∂^{2k}H = −2^{2k}Γ((m + 2k + 1)/2)/π^{(m−2k+1)/2} U*_{−m−2k}`:
`(−∂)^{2k}H = b_{−2k−1}`, in each coordinate; at `k = 0`, `H = −(2/σ_{m+1})Fp ω/r^m`. -/
theorem formula_2_7_even {m : ℕ} (hm : 0 < m) (k : ℕ) (j : Fin m) :
    (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[2 * k]
        (chainDist m (-1) 0 ChainCoeff.b) = chainDist m (-2 * k - 1) 0 ChainCoeff.b ∧
      chainDistB (m := m) (-2 * k - 1) 0 j = ((-(2 ^ (2 * k) *
        Real.Gamma (((m : ℝ) + 2 * k + 1) / 2) / Real.pi ^ (((m : ℝ) - 2 * k + 1) / 2)) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) - 2 * k) :=
  ⟨(iterate_neg_chainDiracDist_two_mul hm k).2, chainDistB_neg_two_mul_sub_one hm k j⟩

/-- **[BDeBDeS15, (2.7)], p. 7**: `∂^{2k+1}H = 2^{2k+1}Γ((m + 2k + 1)/2)/π^{(m−2k−1)/2}
T*_{−m−2k−1}`: `(−∂)^{2k+1}H = a_{−2k−2}`, so `∂^{2k+1}H = −a_{−2k−2}`; at `k = 0` the
Hilbert–Dirac kernel `(−Δ)^{1/2} = ∂H∗ = 2Γ((m + 1)/2)/π^{(m−1)/2} T*_{−m−1}`. -/
theorem formula_2_7_odd {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (fun D (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) => -chainDiracDist D ℓ)^[2 * k + 1]
        (chainDist m (-1) 0 ChainCoeff.b) = chainDist m (-2 * k - 2) 0 ChainCoeff.a ∧
      chainDistA (m := m) (-2 * k - 2) 0 = ((-(2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) + 2 * k + 1) / 2) / Real.pi ^ (((m : ℝ) - 2 * k - 1) / 2)) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) - 2 * k - 1) :=
  ⟨(iterate_neg_chainDiracDist_two_mul_add_one hm k).2, chainDistA_neg_two_mul_sub_two hm k⟩

/-- **[BDeBDeS15, (2.8)], p. 7**: `∂^{−2k}H = −2^{−2k}Γ((m − 2k + 1)/2)/π^{(m+2k+1)/2} U*_{−m+2k}`
is the fundamental solution of `^{2k}H = ∂^{2k}H∗`: it is `b_{2k−1}` and `b_{−2k−1} ∗ b_{2k−1} =
δ`, `2k < m`. -/
theorem formula_2_8_even {m : ℕ} (k : ℕ) (hk : 2 * k < m) (j : Fin m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2 * k - 1) 0 ChainCoeff.b)
        (chainDist m (2 * k - 1) 0 ChainCoeff.b) (chainDist m (-1) 0 ChainCoeff.a) ∧
      chainDistB (m := m) (2 * k - 1) 0 j = ((-(1 / 2 ^ (2 * k) *
        Real.Gamma (((m : ℝ) - 2 * k + 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k) :=
  ⟨(isBasisConvolution_chainDist_ab (by omega) (by omega) (by omega) (by ring) (by omega) le_rfl
    le_rfl (add_zero 0)).1.2, chainDistB_two_mul_sub_one k hk j⟩

/-- **[BDeBDeS15, (2.8)], p. 7**: `∂^{−2k−1}H = 2^{−2k−1}Γ((m − 2k − 1)/2)/π^{(m+2k+1)/2}
T*_{−m+2k+1}` (printed with `k + 1` for `k`) is the fundamental solution of `^{2k+1}H`: it is
`−a_{2k}` and `a_{−2k−2} ∗ a_{2k} = δ`, `2k + 1 < m`. -/
theorem formula_2_8_odd {m : ℕ} (k : ℕ) (hk : 2 * k + 1 < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2 * k - 2) 0 ChainCoeff.a)
        (chainDist m (2 * k) 0 ChainCoeff.a) (chainDist m (-1) 0 ChainCoeff.a) ∧
      chainDistA (m := m) (2 * k) 0 = ((-(1 / 2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) - 2 * k - 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k + 1) :=
  ⟨(isBasisConvolution_chainDist_ab (by omega) (by omega) (by omega) (by ring) (by omega) le_rfl
    le_rfl (add_zero 0)).1.1, chainDistA_two_mul k hk⟩

/-- **[BDeBDeS15, Proposition 2.2], p. 8**: for odd `m = 2r + 1`, `F_{m+2j} = (p_{2j} ln r +
q_{2j})T*_{2j}` is the fundamental solution of `^{m+2j}H = ∂^{m+2j}H∗`: `^{m+2j}H ∗ F =
∑ᵢ 𝓗ᵢ ∗ Eᵢ = δ` with `Eᵢ = −∂ᵢ(−Δ)^{r+j}F`, a genuine convolution, the constants of
Proposition 2.1. -/
theorem proposition_2_2_even {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {r : ℕ}
    (hm : Module.finrank ℝ V = 2 * r + 1) (j : ℕ) (E : ι → 𝓢'(V, ℂ))
    (hE : ∀ i (φ : 𝓢(V, ℂ)), E i φ = pEven (Module.finrank ℝ V) j * (radialNormalizer V (2 * j) *
        ∫ x, (‖x‖ : ℂ) ^ (2 * j : ℂ) * Complex.log ‖x‖ *
          (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ)) x) +
      qEven (Module.finrank ℝ V) j * tStar V (2 * j)
        (∂_{b i} ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + r] φ))) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) E
      (TemperedDistribution.delta (0 : V)) :=
  isTemperedConvolutionSum_hilbertDirac_fundamental_odd_dim b hm j _ E hE

/-- **[BDeBDeS15, Proposition 2.2], p. 8**: for odd `m = 2r + 1`, `F_{m+2j+1} = (p_{2j+1} ln r +
q_{2j+1})U*_{2j+1}` is the fundamental solution of `^{m+2j+1}H`, the scalar part
`−∑ᵢ 𝓗ᵢ ∗ (−Δ)^{r+j+1}Fᵢ = δ` (`Eᵢ = −(−Δ)^{r+j+1}Fᵢ`), a genuine convolution. -/
theorem proposition_2_2_odd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {r : ℕ}
    (hm : Module.finrank ℝ V = 2 * r + 1) (j : ℕ) (E : ι → 𝓢'(V, ℂ))
    (hE : ∀ i (φ : 𝓢(V, ℂ)), E i φ = -(pOdd (Module.finrank ℝ V) j *
      (radialNormalizer V (2 * j + 1 + 1) * ∫ x, (‖x‖ : ℂ) ^ (2 * j + 1 : ℂ) * Complex.log ‖x‖ *
        (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ) * ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ) x)) +
      qOdd (Module.finrank ℝ V) j * uStar V (b i) (2 * j + 1)
        ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[j + 1 + r] φ))) :
    IsTemperedConvolutionSum (fun i => hilbertKernelStar V (b i)) E
      (TemperedDistribution.delta (0 : V)) :=
  isTemperedConvolutionSum_hilbertPower_fundamental_odd_dim b hm j _ E hE

/-! ### §3: the potentials in the lower half space -/

/-- **[BDeBDeS15, §3.1], p. 8**: in `ℝ₋^{m+1}` the Cauchy kernel `C⁻_{−1} = ½A⁻_{−1} + ½ē₀B⁻_{−1}`
is monogenic and its components are the Poisson kernels of the upper half space,
`A⁻_{−1} = P = (2/σ_{m+1})x₀/|x|^{m+1}`, `B⁻_{−1} = Q = −(2/σ_{m+1})x̲/|x|^{m+1}`. -/
theorem section_3_1 {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t < 0) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) :
    IsMonogenicHS (chainKernelLower m (-1) ChainCoeff.c) {q | q.2 < 0} ∧
      chainKernelLower m (-1) ChainCoeff.c (x, t) =
        halfSpacePair (chainKernelALower (-1)) (chainKernelBLower (-1)) (x, t) ∧
      (chainKernelALower (-1) (x, t) =
          ((2 / sphereAreaHS m * t / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) ∧
        chainKernelBLower (-1) j (x, t) =
          ((-(2 / sphereAreaHS m * x j / (t ^ 2 + ‖x‖ ^ 2) ^ (((m : ℝ) + 1) / 2)) : ℝ) : ℂ)) :=
  ⟨isMonogenicHS_chainKernelLower_c hm (by omega), chainKernelLower_c_eq_halfSpacePair (by omega) ht,
    chainKernelLower_neg_one_eq ht j x⟩

/-- **[BDeBDeS15, §3.1], p. 9**: `a⁻_{−1} = lim_{x₀→0−} A_{−1} = −δ = −a⁺_{−1}` and
`b⁻_{−1} = lim_{x₀→0−} B_{−1} = H = b⁺_{−1}`. -/
theorem section_3_1_boundary_values {m : ℕ} (hm : 0 < m) :
    (∀ ℓ φ, Tendsto (fun t => ∫ x, cliffordEvalC ℓ (chainKernelLower m (-1) ChainCoeff.c (x, t)) *
      φ x) (𝓝[<] 0) (𝓝 (chainDistLower m (-1) 0 ChainCoeff.c ℓ φ))) ∧
    chainDistLower m (-1) 0 ChainCoeff.a = (fun ℓ => -chainDist m (-1) 0 ChainCoeff.a ℓ) ∧
      chainDistLower m (-1) 0 ChainCoeff.b = chainDist m (-1) 0 ChainCoeff.b :=
  ⟨fun ℓ φ => tendsto_integral_chainKernelLower (by omega) _ ℓ φ,
    chainDistLower_zero_a_odd ⟨-1, by norm_num⟩, chainDistLower_zero_b_odd ⟨-1, by norm_num⟩⟩

/-- **[BDeBDeS15, §3.2], p. 9**: the downstream potentials of the lower half space,
`C⁻_{−k−2} = D̄C⁻_{−k−1}`, are monogenic in `ℝ₋^{m+1}`. -/
theorem section_3_2_downstream {m : ℕ} (hm : 0 < m) (k : ℕ) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : q.2 < 0) :
    cauchyRiemannConjHS (chainKernelLower m (-k - 1) ChainCoeff.c) q =
        chainKernelLower m (-k - 2) ChainCoeff.c q ∧
      IsMonogenicHS (chainKernelLower m (-k - 2) ChainCoeff.c) {q | q.2 < 0} :=
  ⟨cauchyRiemannConjHS_chainKernelLower_c_eq hm (by omega) (by ring) hq,
    isMonogenicHS_chainKernelLower_c hm (by omega)⟩

/-- **[BDeBDeS15, §3.2], pp. 9–10**: for `ℓ = 1, 2, …`, `a⁻_{−2ℓ} = a⁺_{−2ℓ}`,
`a⁻_{−2ℓ−1} = −a⁺_{−2ℓ−1}`, `b⁻_{−2ℓ} = −b⁺_{−2ℓ}`, `b⁻_{−2ℓ−1} = b⁺_{−2ℓ−1}`, with
`a⁺_{−2ℓ} = −∂^{2ℓ−1}H = (−∂)^{2ℓ−1}H`, `b⁺_{−2ℓ} = −∂^{2ℓ−1}δ`, `a⁺_{−2ℓ−1} = ∂^{2ℓ}δ`,
`b⁺_{−2ℓ−1} = ∂^{2ℓ}H`. -/
theorem section_3_2_boundary_values {m : ℕ} (hm : 0 < m) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (chainDistLower m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.a = chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.a ∧
      chainDistLower m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.a =
        (fun l => -chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.a l) ∧
      chainDistLower m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.b =
        (fun l => -chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.b l) ∧
      chainDistLower m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.b =
        chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.b) ∧
    ((chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.a =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ - 1] (chainDist m (-1) 0 ChainCoeff.b) ∧
      chainDist m (-(2 * (ℓ : ℤ))) 0 ChainCoeff.b =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ - 1] (chainDist m (-1) 0 ChainCoeff.a)) ∧
    (chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.a =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ] (chainDist m (-1) 0 ChainCoeff.a) ∧
      chainDist m (-(2 * (ℓ : ℤ)) - 1) 0 ChainCoeff.b =
        (fun D (l : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) =>
          -chainDiracDist D l)^[2 * ℓ] (chainDist m (-1) 0 ChainCoeff.b))) :=
  ⟨⟨chainDistLower_zero_a_even ⟨-ℓ, by ring⟩, chainDistLower_zero_a_odd ⟨-ℓ - 1, by ring⟩,
    chainDistLower_zero_b_even ⟨-ℓ, by ring⟩, chainDistLower_zero_b_odd ⟨-ℓ - 1, by ring⟩⟩,
    chainDist_neg_eq_iterate hm ℓ hℓ⟩

/-- **[BDeBDeS15, §3.3], p. 10**: Green's function `A₀ = −(2/(m − 1))(1/σ_{m+1})/|x|^{m−1}` in
`ℝ₋^{m+1}`, `a⁻₀ = a⁺₀`. -/
theorem section_3_3_green {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : t < 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    chainKernelALower 0 (x, t) = ((-(2 / ((m : ℝ) - 1) * (1 / sphereAreaHS m)) *
      (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) ∧
    chainDistLower m 0 0 ChainCoeff.a = chainDist m 0 0 ChainCoeff.a :=
  ⟨chainKernelALower_zero_eq hm ht x, chainDistLower_zero_a_even ⟨0, rfl⟩⟩

/-- **[BDeBDeS15, (3.1)], p. 10, odd `m`**: in `ℝ₋^{m+1}` the conjugate harmonic of `A₀` is
`B₀ = (2/σ_{m+1})(x̲/|x̲|^m)F_m(|x̲|/x₀)`: `½A₀ + ½ē₀B₀ = C⁻₀`, monogenic. -/
theorem section_3_3_formula_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : q.2 < 0) :
    halfSpacePair (fun q : EuclideanSpace ℝ (Fin m) × ℝ => chainKernelA 0 (q.1, -q.2))
        (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) q =
      chainKernelLower m 0 ChainCoeff.c q ∧
    IsMonogenicHS (chainKernelLower m 0 ChainCoeff.c) {q | q.2 < 0} :=
  ⟨halfSpacePair_formula_zero_odd hm hodd hq, isMonogenicHS_chainKernelLower_c (by omega) (by omega)⟩

/-- **[BDeBDeS15, §3.3], p. 11**: `lim_{x₀→0+} B₀ = (1/σ_m)x̲/r^m`, `lim_{x₀→0−} B₀ =
(−1)^m(1/σ_m)x̲/r^m` for the printed (3.1), `x̲ ≠ 0`, in each coordinate, and in distributional
sense `lim_{x₀→0−} B₀ = (−1)^m b⁺₀`. -/
theorem section_3_3_limits {m : ℕ} (hm : 2 ≤ m) (j : Fin m) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ≠ 0) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t => chainKernelB 0 j (x, t)) (𝓝[>] 0)
        (𝓝 ((1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (x j / ‖x‖ ^ m) : ℝ) :
          ℂ)) ∧
      Tendsto (fun t => ((poissonConst m * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) : ℝ) : ℂ))
        (𝓝[<] 0) (𝓝 (((-1) ^ m * (1 / (2 * Real.pi ^ ((m : ℝ) / 2) /
          Real.Gamma ((m : ℝ) / 2))) * (x j / ‖x‖ ^ m) : ℝ) : ℂ)) ∧
      Tendsto (fun t => ∫ y, ((poissonConst m * (y j / ‖y‖ ^ m) * upPotF m (‖y‖ / t) : ℝ) : ℂ) *
        φ y) (𝓝[<] 0) (𝓝 ((-1) ^ m * chainDistB 0 0 j φ)) :=
  ⟨tendsto_chainKernelB_zero_boundary' hm j hx, tendsto_formula_B_zero_neg_boundary hm j hx,
    tendsto_integral_formula_B_zero_neg hm j φ⟩

/-- **[BDeBDeS15, §3.3], p. 11**: `b⁻₀ = (−1)^m b⁺₀` for the conjugate harmonic of `A₀` in
`ℝ₋^{m+1}`, odd `m`; and for odd `m`, `B₀` cannot be continued across `ℝᵐ`: no continuous function
on `ℝ^{m+1} ∖ {0}` agrees with (3.1) off `ℝᵐ`. -/
theorem section_3_3_odd {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) (j : Fin m) :
    chainDistLower m 0 0 ChainCoeff.b =
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDist m 0 0 ChainCoeff.b ℓ) ∧
      ∀ G : EuclideanSpace ℝ (Fin m) × ℝ → ℂ, (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 →
        q.2 ≠ 0 → G q = ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) →
        ¬ ContinuousOn G {q | q ≠ 0} :=
  ⟨chainDistLower_zero_b_even_m hodd ⟨0, rfl⟩, fun _ hG =>
    not_continuousOn_formula_B_zero_odd hm hodd j hG⟩

/-- **[BDeBDeS15, Remark 3.1], p. 11**: `C₀ = ½A₀ + ½ē₀B₀` is a monogenic logarithmic function in
the upper and lower half spaces: monogenic, with `D̄C₀ = C_{−1}` in each. -/
theorem remark_3_1 {m : ℕ} (hm : 2 ≤ m) :
    (IsMonogenicHS (chainKernel m 0 ChainCoeff.c) {q | 0 < q.2} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        cauchyRiemannConjHS (chainKernel m 0 ChainCoeff.c) q = chainKernel m (-1) ChainCoeff.c q) ∧
    (IsMonogenicHS (chainKernelLower m 0 ChainCoeff.c) {q | q.2 < 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.2 < 0 →
        cauchyRiemannConjHS (chainKernelLower m 0 ChainCoeff.c) q =
          chainKernelLower m (-1) ChainCoeff.c q) :=
  monogenic_log_chainKernel_upper_lower hm

/-- **[BDeBDeS15, §3.4], pp. 11–12, odd `m`**: in `ℝ₋^{m+1}` the printed `A₁ =
(2/(m − 1))(1/σ_{m+1})r^{2−m}F_{m−2}(r/x₀)` and `B₁ = (2/σ_{m+1})x₀(x̲/r^m)F_m(r/x₀) −
(2/σ_{m+1})(1/(m − 1))x̲/|x|^{m−1}` are `A⁻₁`, `B⁻₁` (at `x̲ ≠ 0`); `C⁻₁` is monogenic in
`ℝ₋^{m+1}`, `a⁻₁ = (−1)^m a⁺₁`, `b⁻₁ = b⁺₁`; and `A₁` cannot be continued across `ℝᵐ`. -/
theorem section_3_4_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) {t : ℝ} (ht : t < 0) (j : Fin m)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ((poissonConst m / ((m : ℝ) - 1) / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) : ℝ) : ℂ) =
        chainKernelALower 1 (x, t) ∧
      ((poissonConst m * t * (x j / ‖x‖ ^ m) * upPotF m (‖x‖ / t) -
        poissonConst m / ((m : ℝ) - 1) * x j * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) : ℝ) : ℂ) =
        chainKernelBLower 1 j (x, t) ∧
      IsMonogenicHS (chainKernelLower m 1 ChainCoeff.c) {q | q.2 < 0} ∧
      chainDistLower m 1 0 ChainCoeff.a =
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDist m 1 0 ChainCoeff.a ℓ) ∧
      chainDistLower m 1 0 ChainCoeff.b = chainDist m 1 0 ChainCoeff.b ∧
      ∀ G : EuclideanSpace ℝ (Fin m) × ℝ → ℂ, (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 →
        q.2 ≠ 0 → G q = ((poissonConst m / ((m : ℝ) - 1) / ‖q.1‖ ^ (m - 2) *
          upPotF (m - 2) (‖q.1‖ / q.2) : ℝ) : ℂ)) → ¬ ContinuousOn G {q | q ≠ 0} :=
  ⟨formula_A_one_neg_odd hm hodd ht hx, formula_B_one_neg_odd hm hodd ht j hx,
    isMonogenicHS_chainKernelLower_c (by omega) (by omega), chainDistLower_zero_a_odd_m hodd
      ⟨0, rfl⟩, chainDistLower_zero_b_odd ⟨0, rfl⟩, fun _ hG => not_continuousOn_formula_A_one_odd hm hodd hG⟩

/-- **[BDeBDeS15, §3.5], pp. 12–13, odd `m`**: in `ℝ₋^{m+1}` the printed `A₂` is `A⁻₂` (at
`x̲ ≠ 0`); `C⁻₂` is monogenic in `ℝ₋^{m+1}`, `a⁻₂ = a⁺₂` (every `m`), `b⁻₂ = (−1)^m b⁺₂`. -/
theorem section_3_5_odd {m : ℕ} (hm : 4 ≤ m) (hodd : Odd m) {t : ℝ} (ht : t < 0)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ((poissonConst m / ((m : ℝ) - 1) * t / ‖x‖ ^ (m - 2) * upPotF (m - 2) (‖x‖ / t) -
      poissonConst m / (((m : ℝ) - 1) * ((m : ℝ) - 3)) * (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) :
        ℝ) : ℂ) = chainKernelALower 2 (x, t) ∧
      IsMonogenicHS (chainKernelLower m 2 ChainCoeff.c) {q | q.2 < 0} ∧
      chainDistLower m 2 0 ChainCoeff.a = chainDist m 2 0 ChainCoeff.a ∧
      chainDistLower m 2 0 ChainCoeff.b =
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDist m 2 0 ChainCoeff.b ℓ) :=
  ⟨formula_A_two_neg_odd hm hodd ht hx, isMonogenicHS_chainKernelLower_c (by omega) (by omega),
    chainDistLower_zero_a_even ⟨1, rfl⟩, chainDistLower_zero_b_even_m hodd ⟨1, rfl⟩⟩

/-- **[BDeBDeS15, §3.6], p. 13, odd `m`**: `A⁻_k = (−1)^m a⁻_j ∗ A⁻_l = (−1)^m b⁻_j ∗ B⁻_l`,
`B⁻_k = (−1)^m a⁻_j ∗ B⁻_l = (−1)^m b⁻_j ∗ A⁻_l` for `j + l + 1 = k`, at every `x₀ ≤ 0` (at
`x₀ = 0` the recursions of the boundary values): `(−1)^m D⁻(j, 0, X) ∗ D⁻(l, x₀, Y) =
D⁻(k, x₀, XY)`, `X, Y ∈ {a, b}`. -/
theorem section_3_6_recursion {m : ℕ} (hm : 0 < m) (hodd : Odd m) {j l k : ℤ} (hj : 0 ≤ j)
    (hl : 0 ≤ l) (hjl : j + l + 1 = k) (hk : k + 1 < m) {t : ℝ} (ht : t ≤ 0) (X Y : ChainCoeff) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1))
      (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m j 0 X ℓ) (chainDistLower m l t Y)
      (chainDistLower m k t (X * Y)) :=
  isBasisConvolution_chainDistLower_odd hm hodd (by omega) (by omega) hjl hk le_rfl ht (zero_add t)
    X Y

/-- **[BDeBDeS15, §3.6], p. 14**: `C^±_k = ½A^±_k + ½ē₀B^±_k` is a monogenic potential of
`C^±_{k−1}` in each half space: `DC^±_k = 0`, `D̄C^±_k = C^±_{k−1}`, `k + 1 < m`. -/
theorem section_3_6_potentials {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    (IsMonogenicHS (chainKernel m k ChainCoeff.c) {q | 0 < q.2} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        cauchyRiemannConjHS (chainKernel m k ChainCoeff.c) q = chainKernel m (k - 1) ChainCoeff.c q) ∧
    (IsMonogenicHS (chainKernelLower m k ChainCoeff.c) {q | q.2 < 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.2 < 0 →
        cauchyRiemannConjHS (chainKernelLower m k ChainCoeff.c) q =
          chainKernelLower m (k - 1) ChainCoeff.c q) :=
  ⟨⟨isMonogenicHS_chainKernel_c hm hk, fun _ hq => (potential_chainKernel_c hm hk rfl hq).1⟩,
    ⟨isMonogenicHS_chainKernelLower_c hm hk, fun _ hq => cauchyRiemannConjHS_chainKernelLower_c hm hk hq⟩⟩

/-- **[BDeBDeS15, §3.6], pp. 14–15, odd `m`**: `a⁺_{2k} = a⁻_{2k} = −2^{−2k−1}Γ((m − 2k − 1)/2)/
π^{(m+2k+1)/2} T*_{−m+2k+1}`, `a⁺_{2k−1} = (−1)^m a⁻_{2k−1} = 2^{−2k}Γ((m − 2k)/2)/π^{(m+2k)/2}
T*_{−m+2k}`, `b⁺_{2k} = (−1)^m b⁻_{2k} = 2^{−2k−1}Γ((m − 2k)/2)/π^{(m+2k+2)/2} U*_{−m+2k+1}`,
`b⁺_{2k−1} = b⁻_{2k−1} = −2^{−2k}Γ((m − 2k + 1)/2)/π^{(m+2k+1)/2} U*_{−m+2k}`, `2k + 1 < m`. -/
theorem section_3_6_explicit {m : ℕ} (hodd : Odd m) (k : ℕ) (hk : 2 * k + 1 < m)
    (j : Fin m) :
    (chainDistLower m (2 * k) 0 ChainCoeff.a = chainDist m (2 * k) 0 ChainCoeff.a ∧
      chainDistA (m := m) (2 * k) 0 = ((-(1 / 2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) - 2 * k - 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k + 1)) ∧
    (chainDistLower m (2 * k - 1) 0 ChainCoeff.a =
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDist m (2 * k - 1) 0 ChainCoeff.a ℓ) ∧
      chainDistA (m := m) (2 * k - 1) 0 = ((1 / 2 ^ (2 * k) * Real.Gamma (((m : ℝ) - 2 * k) / 2) /
        Real.pi ^ (((m : ℝ) + 2 * k) / 2) : ℝ) : ℂ) •
          tStar (EuclideanSpace ℝ (Fin m)) (-(m : ℂ) + 2 * k)) ∧
    (chainDistLower m (2 * k) 0 ChainCoeff.b =
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDist m (2 * k) 0 ChainCoeff.b ℓ) ∧
      chainDistB (m := m) (2 * k) 0 j = ((1 / 2 ^ (2 * k + 1) *
        Real.Gamma (((m : ℝ) - 2 * k) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 2) / 2) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k + 1)) ∧
    (chainDistLower m (2 * k - 1) 0 ChainCoeff.b = chainDist m (2 * k - 1) 0 ChainCoeff.b ∧
      chainDistB (m := m) (2 * k - 1) 0 j = ((-(1 / 2 ^ (2 * k) *
        Real.Gamma (((m : ℝ) - 2 * k + 1) / 2) / Real.pi ^ (((m : ℝ) + 2 * k + 1) / 2)) : ℝ) : ℂ) •
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ) + 2 * k)) :=
  chainDist_boundary_values_explicit_odd hodd k hk j

/-- **[BDeBDeS15, Lemma 3.1], p. 15**: for `k = 1, 2, …`, (i) `−∂a⁺_k = b⁺_{k−1}`, `−∂b⁺_k = a⁺_{k−1}`;
(ii) `−∂a⁻_k = b⁻_{k−1}`, `−∂b⁻_k = a⁻_{k−1}`; (iii) `H[a⁺_k] = b⁺_k`, `H[b⁺_k] = a⁺_k`; and, for
odd `m`, (iv) `H[a⁻_k] = (−1)^m b⁻_k`, `H[b⁻_k] = (−1)^m a⁻_k`, `k + 1 < m`. -/
theorem lemma_3_1 {m : ℕ} (hm : 0 < m) (hodd : Odd m) (k : ℕ) (hkm : (k : ℤ) + 1 < m) :
    (((fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.a) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDist m k 0 ChainCoeff.b) ℓ) =
        chainDist m ((k : ℤ) - 1) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.a) (chainDist m k 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m k 0 ChainCoeff.b) (chainDist m k 0 ChainCoeff.a)) ∧
    ((fun ℓ => -chainDiracDist (chainDistLower m k 0 ChainCoeff.a) ℓ) =
        chainDistLower m ((k : ℤ) - 1) 0 ChainCoeff.b ∧
      (fun ℓ => -chainDiracDist (chainDistLower m k 0 ChainCoeff.b) ℓ) =
        chainDistLower m ((k : ℤ) - 1) 0 ChainCoeff.a) ∧
    (IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDistLower m k 0 ChainCoeff.a)
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m k 0 ChainCoeff.b ℓ) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDistLower m k 0 ChainCoeff.b)
        (fun ℓ => ((-1 : ℂ) ^ m) • chainDistLower m k 0 ChainCoeff.a ℓ)) :=
  neg_chainDiracDist_hilbert_chainDist_upper_lower hm hodd k hkm

/-! ### §4: the representations of `∂ⁿδ` and `∂ⁿH` -/

/-- **[BDeBDeS15, §4.1, (4.1)], p. 16**: `c⁺_{−1} − c⁻_{−1} = a⁺_{−1} = δ`,
`c⁺_{−1} + c⁻_{−1} = ē₀b⁺_{−1} = ē₀H`, and `δ ↔ (C⁺_{−1}, C⁻_{−1})`, `C^±_{−1} =
(1/σ_{m+1})(x₀ − ē₀x̲)/|x|^{m+1}` (`section_3_1`): the Plemelj–Sokhotski formulae. -/
theorem formula_4_1 {m : ℕ} (hm : 0 < m) :
    (∀ ℓ, chainDist m (-1) 0 ChainCoeff.c ℓ - chainDistLower m (-1) 0 ChainCoeff.c ℓ =
        chainDist m (-1) 0 ChainCoeff.a ℓ ∧
      chainDist m (-1) 0 ChainCoeff.c ℓ + chainDistLower m (-1) 0 ChainCoeff.c ℓ =
        chainDist m (-1) 0 ChainCoeff.e0b ℓ) ∧
    IsMonogenicJump m (chainDist m (-1) 0 ChainCoeff.a) (chainKernel m (-1) ChainCoeff.c)
      (chainKernelLower m (-1) ChainCoeff.c) :=
  ⟨chainDist_c_jump_odd ⟨-1, by norm_num⟩, isMonogenicJump_chainDist_a_odd hm (by omega)
    ⟨-1, by norm_num⟩⟩

/-- **[BDeBDeS15, (4.2)], p. 16**, corrected: `H ↔ (C⁺_{−1}ē₀, −C⁻_{−1}ē₀)`, the constant on the
right; the printed `(e₀C⁺_{−1}, ē₀C⁻_{−1})` fails (`formula_4_2_printed`). -/
theorem formula_4_2 {m : ℕ} (hm : 0 < m) :
    IsMonogenicJump m (chainDist m (-1) 0 ChainCoeff.b)
      (fun q => cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m (-1) ChainCoeff.c q))
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m (-1) ChainCoeff.c q)) :=
  isMonogenicJump_chainDist_b_odd hm (by omega) ⟨-1, by norm_num⟩

/-- **[BDeBDeS15, §4.2], p. 17**: `c⁺_{−2} − c⁻_{−2} = ē₀b⁺_{−2} = −ē₀∂δ`,
`c⁺_{−2} + c⁻_{−2} = a⁺_{−2} = −∂H`; `∂H ↔ (−C⁺_{−2}, C⁻_{−2})` and, the constant on the right,
`∂δ = −b_{−2} ↔ (−C⁺_{−2}ē₀, −C⁻_{−2}ē₀)` (the printed `(ē₀C⁺_{−2}, ē₀C⁻_{−2})` fails). -/
theorem section_4_2 {m : ℕ} (hm : 0 < m) :
    (∀ ℓ, chainDist m (-2) 0 ChainCoeff.c ℓ - chainDistLower m (-2) 0 ChainCoeff.c ℓ =
        chainDist m (-2) 0 ChainCoeff.e0b ℓ ∧
      chainDist m (-2) 0 ChainCoeff.c ℓ + chainDistLower m (-2) 0 ChainCoeff.c ℓ =
        chainDist m (-2) 0 ChainCoeff.a ℓ) ∧
    IsMonogenicJump m (fun ℓ => -chainDist m (-2) 0 ChainCoeff.a ℓ)
      (fun q => -chainKernel m (-2) ChainCoeff.c q) (chainKernelLower m (-2) ChainCoeff.c) ∧
    IsMonogenicJump m (fun ℓ => -chainDist m (-2) 0 ChainCoeff.b ℓ)
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m (-2) ChainCoeff.c q))
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m (-2) ChainCoeff.c q)) :=
  ⟨chainDist_c_jump_even ⟨-1, by norm_num⟩, isMonogenicJump_chainDist_a_even hm (by omega)
    ⟨-1, by norm_num⟩, isMonogenicJump_chainDist_b_even hm (by omega) ⟨-1, by norm_num⟩⟩

/-- **[BDeBDeS15, §4.2], p. 17**, the indirect way: `a⁺_{−1} ∗ (−b⁺_{−2}) = −b⁺_{−2}`
(`δ ∗ ∂δ = ∂δ`) and `H[b⁺_{−2}] = b⁺_{−1} ∗ b⁺_{−2} = a⁺_{−2}` (`−H[b_{−2}] = −a_{−2} = ∂H`). -/
theorem section_4_2_indirect {m : ℕ} (hm : 0 < m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.a)
        (chainDist m (-2) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m (-2) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.a) :=
  ⟨(isBasisConvolution_chainDist_ab hm (by omega) (by omega) (by ring) (by omega) le_rfl le_rfl
    (add_zero 0)).2.1, (hilbert_chainDist hm (by omega) (by ring) (by omega) le_rfl).2.1⟩

/-- **[BDeBDeS15, Remark 4.1], p. 17**: `∂H = (−Δ)^{1/2}δ` is scalar, `−a_{−2}`, with symbol
`2π|ξ|`; `(−Δ)^{1/2}(−Δ)^{1/2} = −Δ`: `a_{−2} ∗ a_{−2} = a_{−3} = ∂²δ`; and `∂δ = (−Δ)^{1/2}H`:
`a_{−2} ∗ b_{−1} = b_{−2}`. -/
theorem remark_4_1 {m : ℕ} (hm : 0 < m) :
    IsFunctionDist (𝓕 (chainDistA (m := m) (-2) 0))
        (fun ξ => expC 0 ξ * chainSymbol (-2) ξ) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.a)
        (chainDist m (-2) 0 ChainCoeff.a) (chainDist m (-3) 0 ChainCoeff.a) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2) 0 ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m (-2) 0 ChainCoeff.b) :=
  hilbertDirac_chainDist_neg_two hm

/-- **[BDeBDeS15, §4.3], p. 18**: for `ℓ = 1, 2, …`: `c⁺_{−2ℓ} ∓ c⁻_{−2ℓ} = ē₀b⁺_{−2ℓ}`,
`a⁺_{−2ℓ}`, with `∂^{2ℓ−1}H = −a_{−2ℓ} ↔ (−C⁺_{−2ℓ}, C⁻_{−2ℓ})` and `∂^{2ℓ−1}δ = −b_{−2ℓ} ↔
(−C⁺_{−2ℓ}ē₀, −C⁻_{−2ℓ}ē₀)`; `c⁺_{−2ℓ−1} ∓ c⁻_{−2ℓ−1} = a⁺_{−2ℓ−1}`, `ē₀b⁺_{−2ℓ−1}`, with
`∂^{2ℓ}δ = a_{−2ℓ−1} ↔ (C⁺_{−2ℓ−1}, C⁻_{−2ℓ−1})` and `∂^{2ℓ}H = b_{−2ℓ−1} ↔
(C⁺_{−2ℓ−1}ē₀, −C⁻_{−2ℓ−1}ē₀)` (the printed pairs with `e₀`, `ē₀` on the left fail). -/
theorem section_4_3 {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    IsMonogenicJump m (fun l => -chainDist m (-2 * ℓ - 2) 0 ChainCoeff.a l)
        (fun q => -chainKernel m (-2 * ℓ - 2) ChainCoeff.c q)
        (chainKernelLower m (-2 * ℓ - 2) ChainCoeff.c) ∧
      IsMonogenicJump m (fun l => -chainDist m (-2 * ℓ - 2) 0 ChainCoeff.b l)
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernel m (-2 * ℓ - 2) ChainCoeff.c q))
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernelLower m (-2 * ℓ - 2) ChainCoeff.c q)) ∧
      IsMonogenicJump m (chainDist m (-2 * ℓ - 1) 0 ChainCoeff.a)
        (chainKernel m (-2 * ℓ - 1) ChainCoeff.c) (chainKernelLower m (-2 * ℓ - 1) ChainCoeff.c) ∧
      IsMonogenicJump m (chainDist m (-2 * ℓ - 1) 0 ChainCoeff.b)
        (fun q => cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernel m (-2 * ℓ - 1) ChainCoeff.c q))
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernelLower m (-2 * ℓ - 1) ChainCoeff.c q)) :=
  ⟨isMonogenicJump_chainDist_a_even hm (by omega) ⟨-ℓ - 1, by ring⟩, isMonogenicJump_chainDist_b_even
    hm (by omega) ⟨-ℓ - 1, by ring⟩, isMonogenicJump_chainDist_a_odd hm (by omega) ⟨-ℓ - 1, by ring⟩,
    isMonogenicJump_chainDist_b_odd hm (by omega) ⟨-ℓ - 1, by ring⟩⟩

/-- **[BDeBDeS15, Remark 4.2], p. 18**: `∂^{2ℓ−1}H = −a_{−2ℓ}` has the symbol `(2π|ξ|)^{2ℓ−1}` of
`(−Δ)^{ℓ−1/2}`, and `∂^{2ℓ−1}δ = (−Δ)^{ℓ−1/2}H`: `a_{−2ℓ} ∗ b_{−1} = b_{−2ℓ}`. -/
theorem remark_4_2 {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    IsFunctionDist (𝓕 (chainDistA (m := m) (-2 * ℓ - 2) 0))
        (fun ξ => expC 0 ξ * chainSymbol (-2 * ℓ - 2) ξ) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-2 * ℓ - 2) 0 ChainCoeff.a)
        (chainDist m (-1) 0 ChainCoeff.b) (chainDist m (-2 * ℓ - 2) 0 ChainCoeff.b) :=
  ⟨isFunctionDist_fourier_chainDistA (by omega) le_rfl, (isBasisConvolution_chainDist_ab hm
    (by omega) (by omega) (by ring) (by omega) le_rfl le_rfl (add_zero 0)).2.1⟩

/-! ### §5: the representations of `∂^{−n}δ` and `∂^{−n}H` -/

/-- **[BDeBDeS15, §5.1], p. 19, (5.2)**: for odd `m`, `c⁺₀ − c⁻₀ = ē₀b⁺₀ = e₀∂^{−1}δ` and
`c⁺₀ + c⁻₀ = a⁺₀ = −∂^{−1}H`, and `∂^{−1}H = −a₀ ↔ (−C⁺₀, C⁻₀)`; the representation holds for
every `m ≥ 2` (`section_5_1_even_printed`). -/
theorem formula_5_2 {m : ℕ} (hm : 2 ≤ m) :
    (∀ ℓ, chainDist m 0 0 ChainCoeff.c ℓ - chainDistLower m 0 0 ChainCoeff.c ℓ =
        chainDist m 0 0 ChainCoeff.e0b ℓ ∧
      chainDist m 0 0 ChainCoeff.c ℓ + chainDistLower m 0 0 ChainCoeff.c ℓ =
        chainDist m 0 0 ChainCoeff.a ℓ) ∧
    IsMonogenicJump m (fun ℓ => -chainDist m 0 0 ChainCoeff.a ℓ)
      (fun q => -chainKernel m 0 ChainCoeff.c q) (chainKernelLower m 0 ChainCoeff.c) :=
  ⟨chainDist_c_jump_even ⟨0, rfl⟩, isMonogenicJump_chainDist_a_even (by omega) (by omega) ⟨0, rfl⟩⟩

/-- **[BDeBDeS15, (5.1)], p. 19**, corrected: `∂^{−1}δ = −b₀ ↔ (−C⁺₀ē₀, −C⁻₀ē₀)`, the constant on
the right (the printed `(ē₀C⁺₀, ē₀C⁻₀)` fails, `formula_5_1_printed`), every `m ≥ 2`. -/
theorem formula_5_1 {m : ℕ} (hm : 2 ≤ m) :
    IsMonogenicJump m (fun ℓ => -chainDist m 0 0 ChainCoeff.b ℓ)
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m 0 ChainCoeff.c q))
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m 0 ChainCoeff.c q)) :=
  isMonogenicJump_chainDist_b_even (by omega) (by omega) ⟨0, rfl⟩

/-- **[BDeBDeS15, §5.1], p. 19**, the indirect way: `∂^{−1}δ = a⁺_{−1} ∗ ∂^{−1}δ`
(`a_{−1} ∗ b₀ = b₀`) and `∂^{−1}H = −b⁺₀ ∗ H = −a⁺₀` (`H ∗ b₀ = a₀`). -/
theorem section_5_1_indirect {m : ℕ} (hm : 2 ≤ m) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.a)
        (chainDist m 0 0 ChainCoeff.b) (chainDist m 0 0 ChainCoeff.b) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) 0 ChainCoeff.b)
        (chainDist m 0 0 ChainCoeff.b) (chainDist m 0 0 ChainCoeff.a) :=
  ⟨(isBasisConvolution_chainDist_ab (by omega) (by omega) (by omega) (by ring) (by omega) le_rfl
    le_rfl (add_zero 0)).2.1, (hilbert_chainDist (by omega) (by omega) (by ring) (by omega)
      le_rfl).2.1⟩

/-- **[BDeBDeS15, §5.1], p. 19**: the Plemelj–Sokhotski representation `∂^{−1}δ ↔
((C_{−1}(x₀, ·) ∗ ∂^{−1}δ)⁺, (C_{−1}(x₀, ·) ∗ ∂^{−1}δ)⁻)`, `∂^{−1}δ = −b₀`: the convolutions are
`C(0, −ch)`, `C⁻(0, −ch)`, `ch = ½(h + ē₀)`, monogenic, the jump `−b₀` (every `m ≥ 2`). -/
theorem section_5_1_plemelj {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ≤ 0) :
    IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDist m (-1) t ChainCoeff.c)
        (fun ℓ => -chainDist m 0 0 ChainCoeff.b ℓ)
        (chainDist m 0 t ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b))) ∧
      IsBasisConvolution (euclideanCliffordBasis (m + 1)) (chainDistLower m (-1) s ChainCoeff.c)
        (fun ℓ => -chainDist m 0 0 ChainCoeff.b ℓ)
        (chainDistLower m 0 s ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b))) ∧
      IsMonogenicJump m (fun ℓ => -chainDist m 0 0 ChainCoeff.b ℓ)
        (chainKernel m 0 ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b)))
        (chainKernelLower m 0 ((-1 : ℂ) • (ChainCoeff.c * ChainCoeff.b))) :=
  plemelj_neg_chainDist_zero_b hm ht hs

/-- **[BDeBDeS15, Remark 5.1], p. 19**, corrected: (i) `∂^{−1}δ = −b₀ = E₁`, `E₁ = −(1/σ_m)x̲/r^m`
the fundamental solution of `∂` (printed `−E₁`, `remark_5_1_printed`), in each coordinate;
(ii) `C₀` is the monogenic logarithmic function of the half spaces (`remark_3_1`). -/
theorem remark_5_1 {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    IsFunctionDist (-chainDistB (m := m) 0 0 j) fun x =>
      ((-(1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2))) * (x j / ‖x‖ ^ m) : ℝ) :
        ℂ) :=
  isFunctionDist_neg_chainDistB_zero_zero hm j

/-- **[BDeBDeS15, §5.2, (5.3)], p. 20**: for odd `m`, `c⁺₁ − c⁻₁ = a⁺₁ = ∂^{−2}δ`,
`c⁺₁ + c⁻₁ = ē₀b⁺₁ = ē₀∂^{−2}H`, and `∂^{−2}δ ↔ (C⁺₁, C⁻₁)`, every `m ≥ 3`. -/
theorem formula_5_3 {m : ℕ} (hm : 3 ≤ m) :
    (∀ ℓ, chainDist m 1 0 ChainCoeff.c ℓ - chainDistLower m 1 0 ChainCoeff.c ℓ =
        chainDist m 1 0 ChainCoeff.a ℓ ∧
      chainDist m 1 0 ChainCoeff.c ℓ + chainDistLower m 1 0 ChainCoeff.c ℓ =
        chainDist m 1 0 ChainCoeff.e0b ℓ) ∧
    IsMonogenicJump m (chainDist m 1 0 ChainCoeff.a) (chainKernel m 1 ChainCoeff.c)
      (chainKernelLower m 1 ChainCoeff.c) :=
  ⟨chainDist_c_jump_odd ⟨0, rfl⟩, isMonogenicJump_chainDist_a_odd (by omega) (by omega) ⟨0, rfl⟩⟩

/-- **[BDeBDeS15, (5.4)], p. 20**, corrected: `∂^{−2}H = b₁ ↔ (C⁺₁ē₀, −C⁻₁ē₀)`, the constant on the
right (the printed `(e₀C⁺₁, ē₀C⁻₁)` fails, `formula_5_4_printed`), every `m ≥ 3`. -/
theorem formula_5_4 {m : ℕ} (hm : 3 ≤ m) :
    IsMonogenicJump m (chainDist m 1 0 ChainCoeff.b)
      (fun q => cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernel m 1 ChainCoeff.c q))
      (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
        (chainKernelLower m 1 ChainCoeff.c q)) :=
  isMonogenicJump_chainDist_b_odd (by omega) (by omega) ⟨0, rfl⟩

/-- **[BDeBDeS15, Remark 5.2], p. 20**: the complex hyperfunctions `xY(−x) ↔
((1/2πi)z(ln z − 1), (1/2πi)z(ln z − 1))` and `x(ln|x| − 1) ↔ (½z(ln z − 1), −½z(ln z − 1))`, the
one-dimensional counterparts of (5.3), (5.4). -/
theorem remark_5_2 (φ : 𝓢(ℝ, ℂ)) :
    (∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : ℝ, (1 / (2 * Real.pi * Complex.I) * (((x : ℂ) + y * Complex.I) *
        (Complex.log ((x : ℂ) + y * Complex.I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : ℝ, (1 / (2 * Real.pi * Complex.I) * (((x : ℂ) - y * Complex.I) *
        (Complex.log ((x : ℂ) - y * Complex.I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₂) ∧
      ∫ x : ℝ, (if x < 0 then (x : ℂ) else 0) * φ x = L₁ - L₂) ∧
    (∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : ℝ, (1 / 2 * (((x : ℂ) + y * Complex.I) *
        (Complex.log ((x : ℂ) + y * Complex.I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : ℝ, (-(1 / 2) * (((x : ℂ) - y * Complex.I) *
        (Complex.log ((x : ℂ) - y * Complex.I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₂) ∧
      ∫ x : ℝ, ((x : ℂ) * (((Real.log |x| : ℝ) : ℂ) - 1)) * φ x = L₁ - L₂) :=
  hyperfunction_mul_log_sub_one φ

/-- **[BDeBDeS15, §5.3], pp. 20–21**: for `k = 1, 2, …`: `∂^{−2k}δ = a_{2k−1} ↔ (C⁺_{2k−1},
C⁻_{2k−1})`, `∂^{−2k}H = b_{2k−1} ↔ (C⁺_{2k−1}ē₀, −C⁻_{2k−1}ē₀)`, `∂^{−2k−1}δ = −b_{2k} ↔
(−C⁺_{2k}ē₀, −C⁻_{2k}ē₀)`, `∂^{−2k−1}H = −a_{2k} ↔ (−C⁺_{2k}, C⁻_{2k})`, `2k + 1 < m` (the paper
assumes `m` odd; the printed pairs with the constant on the left fail). -/
theorem section_5_3 {m : ℕ} (k : ℕ) (hk : 2 * k + 1 < m) :
    IsMonogenicJump m (chainDist m (2 * k - 1) 0 ChainCoeff.a)
        (chainKernel m (2 * k - 1) ChainCoeff.c) (chainKernelLower m (2 * k - 1) ChainCoeff.c) ∧
      IsMonogenicJump m (chainDist m (2 * k - 1) 0 ChainCoeff.b)
        (fun q => cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernel m (2 * k - 1) ChainCoeff.c q))
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernelLower m (2 * k - 1) ChainCoeff.c q)) ∧
      IsMonogenicJump m (fun l => -chainDist m (2 * k) 0 ChainCoeff.b l)
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernel m (2 * k) ChainCoeff.c q))
        (fun q => -cliffordLift m (LinearMap.mulRight ℝ (conjGenZero m))
          (chainKernelLower m (2 * k) ChainCoeff.c q)) ∧
      IsMonogenicJump m (fun l => -chainDist m (2 * k) 0 ChainCoeff.a l)
        (fun q => -chainKernel m (2 * k) ChainCoeff.c q) (chainKernelLower m (2 * k) ChainCoeff.c) :=
  isMonogenicJump_chainDist_upstream k hk

/-! ### Errata -/

/-- **[BDeBDeS15, (4.2)], p. 16**, as printed: `H ↔ (e₀C⁺_{−1}, ē₀C⁻_{−1})`, `e₀ = −ē₀`. It fails:
`e₀C⁺_{−1}` is not monogenic (`formula_4_2`). -/
theorem formula_4_2_printed {m : ℕ} (hm : 0 < m) :
    ¬ IsMonogenicJump m (chainDist m (-1) 0 ChainCoeff.b)
      (fun q => (-1 : ℂ) • cliffordLift m (conjGenZeroOp m) (chainKernel m (-1) ChainCoeff.c q))
      (fun q => cliffordLift m (conjGenZeroOp m) (chainKernelLower m (-1) ChainCoeff.c q)) :=
  not_isMonogenicJump_conjGenZeroOp hm (by omega) (by norm_num) _ _

/-- **[BDeBDeS15, §§4.2–4.3], pp. 17–18**, as printed: `∂^{2ℓ−1}δ ↔ (ē₀C⁺_{−2ℓ}, ē₀C⁻_{−2ℓ})` and
`∂^{2ℓ}H ↔ (e₀C⁺_{−2ℓ−1}, ē₀C⁻_{−2ℓ−1})`. They fail: `ē₀C⁺` is not monogenic (`section_4_2`,
`section_4_3`). -/
theorem section_4_3_printed {m : ℕ} (hm : 0 < m) (ℓ : ℕ) :
    ¬ IsMonogenicJump m (fun l => -chainDist m (-2 * ℓ - 2) 0 ChainCoeff.b l)
        (fun q => (1 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (chainKernel m (-2 * ℓ - 2) ChainCoeff.c q))
        (fun q => cliffordLift m (conjGenZeroOp m) (chainKernelLower m (-2 * ℓ - 2) ChainCoeff.c q)) ∧
      ¬ IsMonogenicJump m (chainDist m (-2 * ℓ - 1) 0 ChainCoeff.b)
        (fun q => (-1 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (chainKernel m (-2 * ℓ - 1) ChainCoeff.c q))
        (fun q => cliffordLift m (conjGenZeroOp m) (chainKernelLower m (-2 * ℓ - 1) ChainCoeff.c q)) :=
  ⟨not_isMonogenicJump_conjGenZeroOp hm (by omega) one_ne_zero _ _,
    not_isMonogenicJump_conjGenZeroOp hm (by omega) (by norm_num) _ _⟩

/-- **[BDeBDeS15, (5.1), (5.4), §5.3], pp. 19–21**, as printed: `∂^{−1}δ ↔ (ē₀C⁺₀, ē₀C⁻₀)`,
`∂^{−2}H ↔ (e₀C⁺₁, ē₀C⁻₁)`, `∂^{−2k}H ↔ (e₀C⁺_{2k−1}, ē₀C⁻_{2k−1})`, `∂^{−2k−1}δ ↔ (ē₀C⁺_{2k},
ē₀C⁻_{2k})`. They fail: `ē₀C⁺_k` is not monogenic (`formula_5_1`, `formula_5_4`, `section_5_3`). -/
theorem formula_5_1_printed {m : ℕ} (k : ℕ) (hk : 2 * k + 1 < m) :
    ¬ IsMonogenicJump m (fun l => -chainDist m (2 * k) 0 ChainCoeff.b l)
        (fun q => (1 : ℂ) • cliffordLift m (conjGenZeroOp m) (chainKernel m (2 * k) ChainCoeff.c q))
        (fun q => cliffordLift m (conjGenZeroOp m) (chainKernelLower m (2 * k) ChainCoeff.c q)) ∧
      ¬ IsMonogenicJump m (chainDist m (2 * k - 1) 0 ChainCoeff.b)
        (fun q => (-1 : ℂ) • cliffordLift m (conjGenZeroOp m)
          (chainKernel m (2 * k - 1) ChainCoeff.c q))
        (fun q => cliffordLift m (conjGenZeroOp m) (chainKernelLower m (2 * k - 1) ChainCoeff.c q)) :=
  ⟨not_isMonogenicJump_conjGenZeroOp (by omega) (by omega) one_ne_zero _ _,
    not_isMonogenicJump_conjGenZeroOp (by omega) (by omega) (by norm_num) _ _⟩

/-- **[BDeBDeS15, §3.3], p. 11, and Remark 3.1**, as printed: for even `m`, the printed (3.1) is
in `ℝ₋^{m+1}` a conjugate harmonic to `A₀`, so that `C₀` continues across `ℝᵐ` to a monogenic
function in `ℝ^{m+1} ∖ {0}`. It fails: `½A₀ + ½ē₀B₀` with (3.1) at `x₀ < 0` is the even reflection
of `C₀`, not monogenic (`section_3_3_formula_odd` for odd `m`). -/
theorem section_3_3_even_printed {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    ¬ IsMonogenicHS (halfSpacePair (fun q : EuclideanSpace ℝ (Fin m) × ℝ => chainKernelA 0 (q.1, -q.2))
        (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)))
      {q | q.2 < 0} ∧
    ¬ ∃ G : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsMonogenicHS G {q | q ≠ 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.2 < 0 →
        G q = halfSpacePair (fun q : EuclideanSpace ℝ (Fin m) × ℝ => chainKernelA 0 (q.1, -q.2))
          (fun j q => ((poissonConst m * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) : ℝ) : ℂ)) q :=
  ⟨not_isMonogenicHS_halfSpacePair_formula_zero_even hm he,
    not_exists_monogenic_formula_zero_even hm he⟩

/-- **[BDeBDeS15, §3.4], p. 11**, as printed: for even `m`, `A₁` continues through `ℝᵐ ∖ {0}` to a
harmonic function in `ℝ^{m+1} ∖ {0}`. It fails: the printed `A₁` is even in `x₀` and
`∂_{x₀}A₁ = A₀` jumps to `−A₀`. -/
theorem section_3_4_even_printed {m : ℕ} (hm : 4 ≤ m) (he : Even m) :
    ¬ ∃ G : EuclideanSpace ℝ (Fin m) × ℝ → ℂ, ContDiffOn ℝ 2 G {q | q ≠ 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m /
        ((m : ℝ) - 1) / ‖q.1‖ ^ (m - 2) * upPotF (m - 2) (‖q.1‖ / q.2) : ℝ) : ℂ) :=
  fun ⟨_, hc, hG⟩ => not_contDiffOn_A_one_even hm he hG (hc.of_le (by norm_num))

/-- **[BDeBDeS15, §3.4], p. 12**, as printed: `B₁ = (2/σ_{m+1})(x₀x̲/r^m)F_m(r/x₀) −
(2/σ_{m+1})(1/(m − 1))x̲/r^{m−1}`, `r = |x̲|`. It fails in `ℝ₊^{m+1}`: the last denominator is
`|x|^{m−1}` (`section_3_4_odd`). -/
theorem section_3_4_B_one_printed {m : ℕ} (hm : 3 ≤ m) (j : Fin m) :
    ¬ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 → 0 < q.2 → chainKernelB 1 j q =
      ((poissonConst m * q.2 * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) -
        poissonConst m / ((m : ℝ) - 1) * (q.1 j / ‖q.1‖ ^ (m - 1)) : ℝ) : ℂ) :=
  formula_B_one_printed_ne hm j

/-- **[BDeBDeS15, §3.4], p. 12**, as printed: `B₁` "clearly is harmonic in `ℝ^{m+1} ∖ {0}`". It
fails for odd `m`: `B₁` is even in `x₀` and `∂_{x₀}B₁ = B₀` jumps to `−B₀`. -/
theorem section_3_4_B_one_harmonic_printed {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (j : Fin m) :
    ¬ ∃ G : EuclideanSpace ℝ (Fin m) × ℝ → ℂ, ContDiffOn ℝ 2 G {q | q ≠ 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q =
        ((poissonConst m * q.2 * (q.1 j / ‖q.1‖ ^ m) * upPotF m (‖q.1‖ / q.2) -
          poissonConst m / ((m : ℝ) - 1) * q.1 j * (q.2 ^ 2 + ‖q.1‖ ^ 2) ^ (-((m : ℝ) - 1) / 2) :
            ℝ) : ℂ) :=
  fun ⟨_, hc, hG⟩ => not_contDiffOn_B_one_odd hm hodd j hG (hc.of_le (by norm_num))

/-- **[BDeBDeS15, §3.5], p. 12**, as printed: `A₂` "is a harmonic function in `ℝ^{m+1} ∖ {0}`". It
fails for odd `m`: `A₂` is even in `x₀` and `∂_{x₀}A₂ = A₁` jumps to `−A₁`. -/
theorem section_3_5_A_two_printed {m : ℕ} (hm : 5 ≤ m) (hodd : Odd m) :
    ¬ ∃ G : EuclideanSpace ℝ (Fin m) × ℝ → ℂ, ContDiffOn ℝ 2 G {q | q ≠ 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m /
        ((m : ℝ) - 1) * q.2 / ‖q.1‖ ^ (m - 2) * upPotF (m - 2) (‖q.1‖ / q.2) - poissonConst m /
          (((m : ℝ) - 1) * ((m : ℝ) - 3)) * (q.2 ^ 2 + ‖q.1‖ ^ 2) ^ (-((m : ℝ) - 3) / 2) : ℝ) : ℂ) :=
  fun ⟨_, hc, hG⟩ => not_contDiffOn_A_two_odd hm hodd hG (hc.of_le (by norm_num))

/-- **[BDeBDeS15, §3.5], p. 13**, as printed: for even `m`, `B₂` "becomes harmonic in
`ℝ^{m+1} ∖ {0}`". It fails: the printed `B₂` is even in `x₀` and `∂_{x₀}B₂ = B₁` jumps to `−B₁`. -/
theorem section_3_5_B_two_printed {m : ℕ} (hm : 4 ≤ m) (he : Even m) (j : Fin m) :
    ¬ ∃ G : EuclideanSpace ℝ (Fin m) × ℝ → ℂ, ContDiffOn ℝ 2 G {q | q ≠ 0} ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.1 ≠ 0 → q.2 ≠ 0 → G q = ((poissonConst m / 2 * q.1 j *
        (q.2 ^ 2 + ‖q.1‖ ^ 2) / ‖q.1‖ ^ m * upPotF m (‖q.1‖ / q.2) - ((m : ℝ) - 3) / ((m : ℝ) - 1) *
          (poissonConst m / 2) * q.1 j / ‖q.1‖ ^ (m - 2) * upPotF (m - 2) (‖q.1‖ / q.2) : ℝ) : ℂ) :=
  fun ⟨_, hc, hG⟩ => not_contDiffOn_B_two_even hm he j hG (hc.of_le (by norm_num))

/-- **[BDeBDeS15, §3.6], p. 14**, as printed: for even `m` the recursion with `(−1)^m = 1` gives in
`ℝ₋^{m+1}` the potentials `C_k(x̲, −x₀)` and these are monogenic. It fails for every `k`. -/
theorem section_3_6_even_printed {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k + 1 < m) :
    ¬ IsMonogenicHS (fun q : EuclideanSpace ℝ (Fin m) × ℝ => chainKernel m k ChainCoeff.c (q.1, -q.2))
      {q | q.2 < 0} :=
  not_isMonogenicHS_chainKernel_refl hm hk

/-- **[BDeBDeS15, §5.1], p. 19**, as printed: for even `m` a representation `∂^{−1}H ↔ (−C⁺₀, G)`
with a monogenic `G` in `ℝ₋^{m+1}` is not possible. It fails: `G = C⁻₀` (`formula_5_2`). -/
theorem section_5_1_even_printed :
    ¬ ∀ m : ℕ, 2 ≤ m → Even m → ¬ ∃ G : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m,
      IsMonogenicJump m (fun ℓ => -chainDist m 0 0 ChainCoeff.a ℓ)
        (fun q => -chainKernel m 0 ChainCoeff.c q) G :=
  fun h => h 2 le_rfl even_two ⟨_, isMonogenicJump_chainDist_a_even (by omega) (by omega) ⟨0, rfl⟩⟩

/-- **[BDeBDeS15, Remark 5.1 (i)], p. 19**, as printed: `∂^{−1}δ = −E₁`, `E₁ = −(1/σ_m)x̲/r^m`. It
fails: `∂^{−1}δ = −b₀ = E₁` (`remark_5_1`). -/
theorem remark_5_1_printed {m : ℕ} (hm : 2 ≤ m) (j : Fin m) :
    ¬ IsFunctionDist (-chainDistB (m := m) 0 0 j) fun x =>
      ((1 / (2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2)) * (x j / ‖x‖ ^ m) : ℝ) : ℂ) :=
  not_isFunctionDist_neg_chainDistB_zero_zero_printed hm j

end CliffordAnalysis.BDeBDeS15
