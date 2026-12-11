/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PolydiscCauchy
public import ClassicalAnalysis.PotentialTheory.HermitianTeodorescuComponents
public import CliffordAnalysis.Distribution.HermitianFundamentalSolution
public import CliffordAnalysis.Distribution.HermitianKernelBlade
public import CliffordAnalysis.Hermitian.HermitianKoppelman

/-!
# [BDeSLES09]: Integral representation formulae in Hermitean Clifford analysis

F. Brackx, H. De Schepper, M. E. Luna-Elizarrarás and M. Shapiro, "Integral representation
formulae in Hermitean Clifford analysis," in K. Gürlebeck and C. Könke (eds.), *18th International
Conference on the Application of Computer Science and Mathematics in Architecture and Civil
Engineering* (IKM 2009, Weimar, 7–9 July 2009), digital proceedings; no Crossref record (searched
by title and authors), no DOI. Read on the PDF in the corpus (13 pp., `dvips` of 2009-06-13, the
proceedings' format), whose pages the docstrings cite; the LaTeX source in the corpus is the same
text. Theorems 1–10 and the displays (1)–(12) are numbered.

The setting: Theorems 1–3 and (8) on `ℝ^m`, `m = n + 1`, with `ℝ_{0,m}`-valued functions; the
Hermitean part on `ℝ^{2n}`, the paper's `n` being `n + 1` (dimension `n + 1 + n + 1`), with
`ℂ_{2n}`-valued functions handled through their real and imaginary parts; the distributions of §3
and the blade-level components of §4 on `ℝ^{2n}` with the paper's `n` written `n`, `0 < n`
(dimension `n + n`). `E| = s_J E s̄_J` (`rotFundamentalSolution (sJSpin n)`), `dσ_{X|} = s_J ν s̄_J dS`
(`rotNormal`), `∂_{X|} = rotDirac (sJSpin n)`; `C`, `C|`, `T`, `T|` are `cCauchyB`, `cCauchyBJ`,
`cTeod`, `cTeodJ`; `𝒯^{(1)}`, `𝒯^{(2)}`, `𝒞^{(1)}`, `𝒞^{(2)}` are `hermTeod₁`, `hermTeod₂`,
`hermCauchyB₁`, `hermCauchyB₂`; `(−1)^{n(n+1)/2}(2i)ⁿ` is `hermConst n`, and `∫ ⋯ dW` is
`hermConst n` times the Lebesgue integral (`hVolW`).

Where the formal statement departs from the paper:

* the bounded domain with smooth boundary is the interior `Ω⁺` of a `SmoothDomain` (a global
  defining function, as in [BDKDeSPS09]); `C₁(Ω̄)` is "of class `C¹` on an open `U ⊇ closure Ω⁺`";
* Theorems 3, 5 and 7 ("`Ω` bounded, `u ∈ C₁(Ω)`") are stated for `u` of class `C¹` on an open `Ω`
  and integrable there, the class under which `T_Ω[u]` is defined ([BDeSLES12b], second Remark);
  Theorem 3 is stated for `m ≥ 2`; Theorem 1 is the formula on `Ω⁺` and the vanishing on `Ω⁻`;
* `T_Ω[u] = −∫_Ω E(Y − X)u(Y) dV(Y)` is `euclidTeodorescu`; in (8) the third term is
  `−∂_X ∫_Ω E(Y − X) g(Y) dV(Y)` as printed;
* the blade-level displays of §4 (p. 10) are stated on the components: `𝒯^{(1)} = Σⱼ 𝔣ⱼ 𝒯⁽¹⁾ⱼ`,
  `𝒯^{(2)} = Σⱼ 𝔣ⱼ† 𝒯⁽²⁾ⱼ` (`hermTeodComp₁`, `hermTeodComp₂`, for `u` with values in any complex
  Banach space, the coordinates of `ℂ_{2n}` among them, and any constant `c`), the dot and wedge
  products acting on the vector parts: `∂_Z · 𝒯^{(1)} = ½Σⱼ ∂_{zⱼ}𝒯⁽¹⁾ⱼ` (`𝔣ₖ† · 𝔣ⱼ = ½δⱼₖ`,
  `section_4_witt_dot`), the coefficient of `𝔣ₖ† ∧ 𝔣ⱼ` in `∂_Z ∧ 𝒯^{(1)}` is `∂_{zₖ}𝒯⁽¹⁾ⱼ`,
  `∂_{Z†} · 𝒯^{(1)} = 0` because `𝔣ₖ · 𝔣ⱼ = 0`, `∂_{Z†} ∧ 𝒯^{(1)} = Σ_{k<j} 𝔣ₖ𝔣ⱼ(∂_{z̄ₖ}𝒯⁽¹⁾ⱼ −
  ∂_{z̄ⱼ}𝒯⁽¹⁾ₖ)` vanishes by `∂_{z̄ₖ}𝒯⁽¹⁾ⱼ = ∂_{z̄ⱼ}𝒯⁽¹⁾ₖ`; the principal values are limits as
  `ε → 0⁺` over `{|X − Y| > ε} ∩ Ω`, and `∂_Z𝓔(Z − W)` in them is `Σⱼₖ 𝔣ₖ†𝔣ⱼ ∂_{zₖ}𝓔ⱼ` read off
  its components (`hermKernelCompDeriv`); likewise `∂_Z · 𝓔 = ½δ` (§3) on the components
  `𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})` (`hermKernel_eq_sum_witt`);
* in the integral forms of `𝒞^{(1)}`, `𝒞^{(2)}` (p. 10) the printed `𝓔(Z − W) dσ_W` and
  `𝓔†(Z − W) dσ_W` are read `𝓔(W − Z) dσ_W` and `𝓔†(W − Z) dσ_W`, the entries of the matrix
  integrand `𝓔(W − Z) dΣ G₀` of Theorem 9 (the printed sign gives neither `C ± C|` nor the Borel–
  Pompeiu formula); the factor of `C ± C|` is the erratum below;
* the second identity of §5 (p. 12) is stated with the common factor `2/a_{2n}` of its two terms
  (`hermRadial`), and `dŵⱼᶜ` read on `∂Ω` is `dzcN` ([BDKDeSPS09]);
* the matrix identities of §4 are stated on first rows, as in [BDKDeSPS09];
* not restated: §1's prose, the recalled setting of §2 beyond (3), (4) and the Witt identities
  (stated where proved, in the Literature files of [BDeSS08b], [BBDeSESS07] and [BDKDeSPS09]), and
  the remarks after Theorems 3 and 9.

The section *Errata* states the printed forms that fail (`decisions.md` D25).

This file is [BDeSLES09]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open scoped TensorProduct Distributions

namespace CliffordAnalysis.BDeSLES09

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))

/-! ## §1: Introduction (pp. 2–3) -/

/-- **[BDeSLES09, (1)], p. 2**: the Cauchy integral formula on a polydisc of `ℂⁿ`. -/
theorem equation_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {m : ℕ}
    {c z : Fin m → ℂ} {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) {f : (Fin m → ℂ) → E}
    (hf : DifferentiableOn ℂ f (closedPolydisc c R)) (hz : z ∈ openPolydisc c R) :
    f z = ((2 * Real.pi * Complex.I) ^ m)⁻¹ • ∯ ξ in T(c, R), (∏ j, (ξ j - z j))⁻¹ • f ξ :=
  eq_inv_smul_torusIntegral hR hf hz

/-- **[BDeSLES09, (2)], p. 2 (the Martinelli–Bochner formula)**: for `f` holomorphic in `Ω⁺` and
of class `C¹` near `closure Ω⁺`, `f(z) = ∫_{∂Ω} f(ξ) U(ξ, z)`, with the forms of `U` read on `∂Ω`
and reordered as in [BDKDeSPS09, §5]. -/
theorem equation_2 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
      -∫ ζ, ((n.factorial : ℂ) / (2 * Real.pi * Complex.I) ^ (n + 1)) *
        ((1 / euclideanNorm (𝔢 ζ - Y) ^ (n + 1 + n + 1) : ℝ) : ℂ) *
          ∑ j, (zbarC n j (𝔢 ζ) - zbarC n j Y) * dzcN D j ζ * φ (𝔢 ζ) ∂D.surfaceMeasure :=
  martinelliBochner hU hsub hφ hhol hY

/-! ## §2: Preliminaries (pp. 3–5) -/

/-- **[BDeSLES09, (3)], p. 3**: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem equation_3 {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j =
      if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSLES09, (4)], p. 5**: `I = I₁ ⋯ Iₙ` with `Iⱼ = 𝔣ⱼ𝔣ⱼ† = ½(1 − i eⱼe_{n+j})`. -/
theorem equation_4 (j : Fin (n + 1)) :
    (𝔖).hermIdem = (List.ofFn (𝔖).wittIdem).prod ∧
      (𝔖).wittIdem j = (𝔖).witt j * (𝔖).wittDagger j ∧
      (𝔖).wittIdem j = (1 / 2 : ℂ) • (1 - Complex.I • ((𝔖).G (Fin.castAdd (n + 1) j) *
        (𝔖).G (Fin.natAdd (n + 1) j))) :=
  ⟨rfl, rfl, CliffordGens.wittIdem_eq _ j⟩

/-- **[BDeSLES09, §2], p. 4**: the Grassmann and duality identities of the Witt basis. -/
theorem section_2_witt (j k : Fin (n + 1)) :
    (𝔖).witt j * (𝔖).witt k + (𝔖).witt k * (𝔖).witt j = 0 ∧
      (𝔖).witt j * (𝔖).wittDagger k + (𝔖).wittDagger k * (𝔖).witt j = if j = k then 1 else 0 :=
  ⟨CliffordGens.witt_anticomm _ j k, CliffordGens.witt_mul_wittDagger_add _ j k⟩

/-- **[BDeSLES09, §2], p. 4**: `Z = Σⱼ 𝔣ⱼ zⱼ` and `Z† = Σⱼ 𝔣ⱼ† zⱼᶜ`. -/
theorem section_2_Z (x : 𝔼) :
    hermZ x = ∑ j, zC n j x • (𝔖).witt j ∧ hermZDagger x = ∑ j, zbarC n j x • (𝔖).wittDagger j :=
  ⟨hermZ_eq_sum x, hermZDagger_eq_sum x⟩

/-! ## §3: Fundamental solutions (pp. 6–7) -/

/-- **[BDeSLES09, §3], p. 6**: `∂_X E = δ` and `∂_{X|} E| = δ`. -/
theorem section_3_fundamental {m : ℕ} (hm : 0 < m) :
    diracD (fundamentalSolutionD (m + m)) = deltaD _ ∧
      twistedDiracD m (twistedFundamentalSolutionD m) = deltaD _ :=
  ⟨diracD_fundamentalSolutionD (by omega), twistedDiracD_twistedFundamentalSolutionD hm⟩

/-- **[BDeSLES09, §3], p. 6**, with `β = Σⱼ𝔣ⱼ†𝔣ⱼ = ½Σⱼ(1 + i eⱼe_{n+j})` (printed with
`½Σⱼ(1 − i eⱼe_{n+j})`, refuted in `section_3_beta_printed`): `∂_X E|` and `∂_{X|} E`. -/
theorem section_3_mixed {m : ℕ} (hm : 0 < m) :
    diracD (twistedFundamentalSolutionD m) =
        (-(Complex.I / m)) • lmulD ((2 : ℂ) • spinEulerD m - (m : ℂ) • 1) (deltaD _) +
          (((m + m : ℕ) / sphereArea (m + m) : ℝ) : ℂ) • fpXXJ m -
          (2 * Complex.I / sphereArea (m + m)) •
            lmulD ((2 : ℂ) • spinEulerD m - (m : ℂ) • 1) (distT (m + m) (-((m + m : ℕ) : ℂ))) ∧
      twistedDiracD m (fundamentalSolutionD (m + m)) =
        (Complex.I / m) • lmulD ((2 : ℂ) • spinEulerD m - (m : ℂ) • 1) (deltaD _) +
          (((m + m : ℕ) / sphereArea (m + m) : ℝ) : ℂ) • fpXJX m +
          (2 * Complex.I / sphereArea (m + m)) •
            lmulD ((2 : ℂ) • spinEulerD m - (m : ℂ) • 1) (distT (m + m) (-((m + m : ℕ) : ℂ))) :=
  ⟨diracD_twistedFundamentalSolutionD hm, twistedDiracD_fundamentalSolutionD hm⟩

/-- **[BDeSLES09, §3], p. 6**: `𝓔 = −(E + iE|)` and `𝓔† = E − iE|` are `2Z/(a_{2n}|Z|^{2n})` and
`2Z†/(a_{2n}|Z|^{2n})`. -/
theorem section_3_kernels (x : 𝔼) :
    hermKernel x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
        euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZ x ∧
      hermKernelDagger x = ((2 / ((sphereMeasure (n + 1 + n + 1)).real univ *
        euclideanNorm x ^ (n + 1 + n + 1)) : ℝ) : ℂ) • hermZDagger x :=
  ⟨hermKernel_eq x, hermKernelDagger_eq x⟩

/-- **[BDeSLES09, §3], p. 6**: `∂_Z𝓔`, `∂_{Z†}𝓔 = 0`, `∂_Z𝓔† = 0`, `∂_{Z†}𝓔†`. -/
theorem section_3_hermitean {m : ℕ} (hm : 0 < m) :
    hDiracZD m (hermKernelD m) = (1 / m : ℂ) • lmulD (spinEulerD m) (deltaD _) +
        (2 / sphereArea (m + m) : ℂ) • lmulD (spinEulerD m) (distT (m + m) (-((m + m : ℕ) : ℂ))) -
          (2 / sphereArea (m + m) * m : ℂ) • fpZdZ m ∧
      hDiracZDaggerD m (hermKernelD m) = 0 ∧ hDiracZD m (hermKernelDaggerD m) = 0 ∧
      hDiracZDaggerD m (hermKernelDaggerD m) =
        (1 / m : ℂ) • lmulD ((m : ℂ) • 1 - spinEulerD m) (deltaD _) +
          (2 / sphereArea (m + m) : ℂ) •
            lmulD ((m : ℂ) • 1 - spinEulerD m) (distT (m + m) (-((m + m : ℕ) : ℂ))) -
          (2 / sphereArea (m + m) * m : ℂ) • fpZZd m :=
  ⟨hDiracZD_hermKernelD hm, hDiracZDaggerD_hermKernelD hm, hDiracZD_hermKernelDaggerD hm,
    hDiracZDaggerD_hermKernelDaggerD hm⟩

/-- **[BDeSLES09, §3], p. 6 (blade level)**: `∂_Z · 𝓔 = ½δ = ∂_{Z†} · 𝓔†`, on the components
`𝓔ⱼ`, `𝓔†ⱼ` of `𝓔 = Σⱼ 𝔣ⱼ𝓔ⱼ`, `𝓔† = Σⱼ 𝔣ⱼ†𝓔†ⱼ`. -/
theorem section_3_blade {m : ℕ} (hm : 0 < m) :
    ∑ j, (1 / 2 : ℂ) • dzD m j (hermKernelCompD m j) = (1 / 2 : ℂ) • deltaD (m + m) ∧
      ∑ j, (1 / 2 : ℂ) • dzbarD m j (hermKernelDaggerCompD m j) = (1 / 2 : ℂ) • deltaD (m + m) :=
  ⟨sum_dzD_hermKernelCompD hm, sum_dzbarD_hermKernelDaggerCompD hm⟩

/-- **[BDeSLES09, §3], p. 6**: `𝓔 = Σⱼ 𝔣ⱼ 𝓔ⱼ` with `𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})`. -/
theorem section_3_components (x : 𝔼) :
    hermKernel x = ∑ j, ((-2 : ℂ) * ((fundamentalSolutionComp (n + 1 + n + 1)
      (Fin.castAdd (n + 1) j) x : ℂ) + Complex.I *
        fundamentalSolutionComp (n + 1 + n + 1) (Fin.natAdd (n + 1) j) x)) • (𝔖).witt j :=
  hermKernel_eq_sum_witt x

/-- **[BDeSLES09, §3], p. 7**: `D_{(Z,Z†)} 𝓔 = δ`, on first rows. -/
theorem section_3_matrix {m : ℕ} (hm : 0 < m) :
    hDiracZD m (hermKernelD m) + hDiracZDaggerD m (hermKernelDaggerD m) = deltaD _ ∧
      hDiracZD m (hermKernelDaggerD m) + hDiracZDaggerD m (hermKernelD m) = 0 :=
  hermDiracMatrix_hermKernelD' hm

/-- **[BDeSLES09, §3], p. 7**: `4 D_{(Z,Z†)} (D_{(Z,Z†)})† = diag(Δ_{2n}, Δ_{2n})`. -/
theorem section_3_laplacian {m : ℕ} (T : CliffordDist (m + m)) :
    (4 : ℂ) • (hDiracZD m (hDiracZDaggerD m T) + hDiracZDaggerD m (hDiracZD m T)) = lapD T ∧
      (4 : ℂ) • (hDiracZD m (hDiracZD m T) + hDiracZDaggerD m (hDiracZDaggerD m T)) = 0 :=
  four_hermDiracMatrix_mul_dagger T

/-- **[BDeSLES09, §3], p. 7**: `G₁₂` is H-monogenic iff `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`. -/
theorem section_3_H_monogenic (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 :=
  Iff.rfl

/-- **[BDeSLES09, §3], p. 7**: `G₀ = diag(g, g)` is H-monogenic iff `g` is h-monogenic. -/
theorem section_3_G0 (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g 0 x ↔ (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) := by
  simp [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero]

/-! ## §4: The Cauchy–Bitsadze and Teodorescu operators (pp. 7–11) -/

/-- **[BDeSLES09, Theorem 1, (5)], p. 7 (Cauchy integral formula)**: for `f` monogenic in `Ω⁺` and
of class `C¹` near `closure Ω⁺`, `C_{∂Ω}[f](X) = ∫_{∂Ω} E(Y − X) n_Y f(Y) dS(Y) = f(X)` in `Ω⁺`, and
`0` in `Ω⁻`. -/
theorem theorem_1 {m : ℕ} (D : SmoothDomain (m + 1)) {f : EuclideanPoint (m + 1) →
    EuclideanCliffordAlgebra (m + 1)} {U : Set (EuclideanPoint (m + 1))} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hmon : ∀ y ∈ domainInner D, smoothDirac f y = 0) {x : EuclideanPoint (m + 1)} :
    (x ∈ domainInner D →
      boundaryFlux D (fun y => fundamentalSolution (m + 1) (y - x)) f = cliffordCoordinates f x) ∧
    (x ∈ domainOuter D → boundaryFlux D (fun y => fundamentalSolution (m + 1) (y - x)) f = 0) :=
  ⟨fun hx => boundaryFlux_eq_of_monogenic D hx hU hsub hf hmon,
    fun hx => boundaryFlux_eq_zero_of_monogenic D hx hU hsub hf hmon⟩

/-- **[BDeSLES09, Theorem 2, (6)], p. 8 (Borel–Pompeiu formula)**: for `g` of class `C¹` near
`closure Ω⁺`, `∫_{∂Ω} E(Y − X) dσ_Y g − ∫_Ω E(Y − X) ∂_Y g dV = g(X)` in `Ω⁺`, `0` in `Ω⁻`. -/
theorem theorem_2 {m : ℕ} (D : SmoothDomain (m + 1)) {g : EuclideanPoint (m + 1) →
    EuclideanCliffordAlgebra (m + 1)} {U : Set (EuclideanPoint (m + 1))} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hg : CliffordContDiffOn 1 g U)
    {x : EuclideanPoint (m + 1)} :
    (x ∈ domainInner D → cliffordCoordinates g x =
      boundaryFlux D (fun y => fundamentalSolution (m + 1) (y - x)) g - ∫ y in domainInner D,
        cliffordCoordinates (fun y => fundamentalSolution (m + 1) (y - x) * smoothDirac g y) y) ∧
    (x ∈ domainOuter D → boundaryFlux D (fun y => fundamentalSolution (m + 1) (y - x)) g -
      ∫ y in domainInner D,
        cliffordCoordinates (fun y => fundamentalSolution (m + 1) (y - x) * smoothDirac g y) y = 0) :=
  ⟨fun hx => cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hx hU hsub hg,
    fun hx => boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hx hU hsub hg⟩

/-- **[BDeSLES09, Theorem 3, (7)], p. 8 (Teodorescu inversion)**: for `u` of class `C¹` on an open
`Ω` and integrable there, `T_Ω[u] = −∫_Ω E(Y − X) u(Y) dV(Y)` is `C¹` and `∂_X T_Ω[u] = u` in `Ω`. -/
theorem theorem_3 {m : ℕ} (hm : 2 ≤ m + 1) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    {u : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)} (hu : CliffordContDiffOn 1 u Ω)
    (hui : Integrable (Ω.indicator (cliffordCoordinates u))) :
    CliffordContDiffOn 1 (euclidTeodorescu Ω u) Ω ∧
      ∀ x ∈ Ω, smoothDirac (euclidTeodorescu Ω u) x = u x :=
  euclidTeodorescu_spec hm hΩ hu hui

/-- **[BDeSLES09, (8)], p. 8 (the Clifford–Koppelman formula)**: `∫_{∂Ω} E(Y − X) dσ_Y g
− ∫_Ω E(Y − X) ∂_Y g dV − ∂_X ∫_Ω E(Y − X) g dV = 2 g(X)` in `Ω⁺`. -/
theorem equation_8 {m : ℕ} (hm : 2 ≤ m + 1) (D : SmoothDomain (m + 1)) {x : EuclideanPoint (m + 1)}
    (hx : x ∈ domainInner D) {g : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {U : Set (EuclideanPoint (m + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hg : CliffordContDiffOn 1 g U) :
    boundaryFlux D (fun y => fundamentalSolution (m + 1) (y - x)) g -
        (∫ y in domainInner D, euclideanCliffordCoordinateEquiv (m + 1)
          (fundamentalSolution (m + 1) (y - x) * smoothDirac g y)) -
      euclideanCliffordCoordinateEquiv (m + 1) (smoothDirac (fun x' =>
        (euclideanCliffordCoordinateEquiv (m + 1)).symm (∫ y in domainInner D,
          euclideanCliffordCoordinateEquiv (m + 1) (fundamentalSolution (m + 1) (y - x') * g y))) x) =
      (2 : ℝ) • euclideanCliffordCoordinateEquiv (m + 1) (g x) :=
  euclidKoppelman hm D hx hU hsub hg

/-- **[BDeSLES09, Theorem 4, (9)], p. 9 (twisted Cauchy integral formula)**: for `f`
`∂_{X|}`-monogenic in `Ω⁺` and of class `C¹` near `closure Ω⁺`, `C|_{∂Ω}[f] = f` in `Ω⁺`. -/
theorem theorem_4 {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸} (hf : PartsContDiffOn f U)
    (hmon : ∀ x ∈ domainInner D, cDiracJ f x = 0) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    cCauchyBJ D f Y = f Y :=
  cCauchyBJ_eq hU hsub hf hmon hY

/-- **[BDeSLES09, Theorem 5, (10)], p. 9 (twisted Teodorescu inversion)**: `T|_Ω[u]` is `C¹` and
`∂_{X|} T|_Ω[u] = u` in `Ω`. -/
theorem theorem_5 {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω)
    (hui : PartsIntegrableOn u Ω) :
    PartsContDiffOn (cTeodJ Ω u) Ω ∧ ∀ x ∈ Ω, cDiracJ (cTeodJ Ω u) x = u x :=
  cTeodJ_spec hΩ hu hui

/-- **[BDeSLES09, Theorem 6, (11)], p. 9 (twisted Borel–Pompeiu formula)**:
`C|_{∂Ω}[g] + T|_Ω[∂_{X|} g] = g` in `Ω⁺`. -/
theorem theorem_6 {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) {Y : 𝔼}
    (hY : Y ∈ domainInner D) : cCauchyBJ D g Y + cTeodJ (domainInner D) (cDiracJ g) Y = g Y :=
  cCauchyBJ_add_cTeodJ hU hsub hg hY

/-- **[BDeSLES09, §4], p. 9**: `𝒯^{(1)}_Ω[u](Z) = −∫_Ω 𝓔(W − Z) u(W) dW` and
`𝒯^{(2)}_Ω[u](Z) = −∫_Ω 𝓔†(W − Z) u(W) dW`; `dW = (−1)^{n(n+1)/2}(2i)ⁿ dV(Y)`. -/
theorem section_4_teodorescu {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {u : 𝔼 → 𝔸} (hu : CCont U u) (Y : 𝔼) :
    hermTeod₁ (domainInner D) u Y = -hVolW D (fun x => hermKernel (x - Y) * u x) ∧
      hermTeod₂ (domainInner D) u Y = -hVolW D (fun x => hermKernelDagger (x - Y) * u x) :=
  ⟨hermTeod₁_eq_integral hsub hu Y, hermTeod₂_eq_integral hsub hu Y⟩

/-- **[BDeSLES09, §4], p. 9**: `dV(X) = (−1)^{n(n−1)/2}(i/2)ⁿ dW`, i.e.
`dW = (−1)^{n(n+1)/2}(2i)ⁿ dV`. -/
theorem section_4_dW (N : ℕ) :
    volForm (N := N) = ((-1 : ℂ) ^ (N * (N - 1) / 2) * (Complex.I / 2) ^ N) • hermVolForm :=
  volForm_eq_hermVolForm

/-- **[BDeSLES09, Theorem 7], p. 9 (Hermitean Teodorescu inversion)**: in `Ω`,
(i) `∂_Z 𝒯^{(1)}[u] + ∂_{Z†} 𝒯^{(2)}[u] = (−1)^{n(n+1)/2}(2i)ⁿ u`;
(ii) `∂_{Z†} 𝒯^{(1)}[u] + ∂_Z 𝒯^{(2)}[u] = 0`; `𝒯^{(1)}[u]`, `𝒯^{(2)}[u]` are `C¹` in `Ω`. -/
theorem theorem_7 {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω)
    (hui : PartsIntegrableOn u Ω) {x : 𝔼} (hx : x ∈ Ω) :
    hDiracZ (hermTeod₁ Ω u) x + hDiracZDagger (hermTeod₂ Ω u) x = hermConst n • u x ∧
      hDiracZDagger (hermTeod₁ Ω u) x + hDiracZ (hermTeod₂ Ω u) x = 0 :=
  hermTeod_spec hΩ hu hui hx

/-- **[BDeSLES09, §4], p. 10**: the matrix form of Theorem 7:
`D_{(Z,Z†)} [[𝒯^{(1)}, 𝒯^{(2)}], [𝒯^{(2)}, 𝒯^{(1)}]] = (−1)^{n(n+1)/2}(2i)ⁿ diag(u, u)`, on first rows. -/
theorem section_4_matrix {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω)
    (hui : PartsIntegrableOn u Ω) {x : 𝔼} (hx : x ∈ Ω) :
    (hDiracZ (hermTeod₁ Ω u) x + hDiracZDagger (hermTeod₂ Ω u) x,
      hDiracZ (hermTeod₂ Ω u) x + hDiracZDagger (hermTeod₁ Ω u) x) = (hermConst n • u x, 0) := by
  obtain ⟨h₁, h₂⟩ := hermTeod_spec hΩ hu hui hx
  exact Prod.ext h₁ ((add_comm _ _).trans h₂)

/-- **[BDeSLES09, §4], p. 10**: the dot products of the Witt basis, `𝔣ₖ† · 𝔣ⱼ = ½δₖⱼ` and
`𝔣ₖ · 𝔣ⱼ = 0 = 𝔣ₖ† · 𝔣ⱼ†`, by which the blade-level formulae read off the components. -/
theorem section_4_witt_dot (j k : Fin (n + 1)) :
    (1 / 2 : ℂ) • ((𝔖).wittDagger k * (𝔖).witt j + (𝔖).witt j * (𝔖).wittDagger k) =
        (1 / 2 : ℂ) • (if j = k then 1 else 0) ∧
      (1 / 2 : ℂ) • ((𝔖).witt k * (𝔖).witt j + (𝔖).witt j * (𝔖).witt k) = 0 ∧
      (1 / 2 : ℂ) • ((𝔖).wittDagger k * (𝔖).wittDagger j + (𝔖).wittDagger j * (𝔖).wittDagger k) = 0 :=
  ⟨congrArg _ ((add_comm _ _).trans (CliffordGens.witt_mul_wittDagger_add _ j k)),
    (congrArg _ (CliffordGens.witt_anticomm _ k j)).trans (smul_zero _),
    (congrArg _ (CliffordGens.wittDagger_anticomm _ k j)).trans (smul_zero _)⟩

/-- **[BDeSLES09, §4], p. 10 (blade level, `𝒯^{(1)}`)**: `∂_Z · 𝒯^{(1)}[u] = ½(−1)^{n(n+1)/2}(2i)ⁿ u`,
the coefficient of `𝔣ₖ† ∧ 𝔣ⱼ` in `∂_Z ∧ 𝒯^{(1)}[u]` is
`(1/n)(−1)^{n(n+1)/2}(2i)ⁿ δⱼₖ u + Pv ∫_Ω ∂_{zₖ}𝓔ⱼ(Z − W) u(W) dW`, and
`∂_{Z†} ∧ 𝒯^{(1)}[u] = 0`. -/
theorem section_4_blade_1 {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (hm : 0 < m) {Ω : Set (EuclideanPoint (m + m))} (hΩ : IsOpen Ω)
    {u : EuclideanPoint (m + m) → F} (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω)
    {x : EuclideanPoint (m + m)} (hx : x ∈ Ω) (c : ℂ) (j k : Fin m) :
    ∑ i, (1 / 2 : ℂ) • ClassicalAnalysis.dzComp m (hermTeodComp₁ m c Ω i u) x i = (c / 2) • u x ∧
      Tendsto (fun ε => c • ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
          hermKernelCompDeriv m j k (x - y) • u y) (𝓝[>] 0)
        (𝓝 (ClassicalAnalysis.dzComp m (hermTeodComp₁ m c Ω j u) x k - (if j = k then c / m else 0) • u x)) ∧
      ClassicalAnalysis.dzbarComp m (hermTeodComp₁ m c Ω j u) x k = ClassicalAnalysis.dzbarComp m (hermTeodComp₁ m c Ω k u) x j :=
  ⟨sum_dz_hermTeodComp₁ hm hΩ hu hui hx c, tendsto_hermTeodComp₁ hm hΩ hu hui hx c j k,
    dzbar_hermTeodComp₁_comm hm hΩ hu hui hx c j k⟩

/-- **[BDeSLES09, §4], p. 10 (blade level, `𝒯^{(2)}`)**: `∂_{Z†} · 𝒯^{(2)}[u] = ½(−1)^{n(n+1)/2}(2i)ⁿ u`,
the coefficient of `𝔣ₖ ∧ 𝔣ⱼ†` in `∂_{Z†} ∧ 𝒯^{(2)}[u]` is
`(1/n)(−1)^{n(n+1)/2}(2i)ⁿ δⱼₖ u + Pv ∫_Ω ∂_{z̄ₖ}𝓔†ⱼ(Z − W) u(W) dW`, and `∂_Z ∧ 𝒯^{(2)}[u] = 0`. -/
theorem section_4_blade_2 {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (hm : 0 < m) {Ω : Set (EuclideanPoint (m + m))} (hΩ : IsOpen Ω)
    {u : EuclideanPoint (m + m) → F} (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω)
    {x : EuclideanPoint (m + m)} (hx : x ∈ Ω) (c : ℂ) (j k : Fin m) :
    ∑ i, (1 / 2 : ℂ) • ClassicalAnalysis.dzbarComp m (hermTeodComp₂ m c Ω i u) x i = (c / 2) • u x ∧
      Tendsto (fun ε => c • ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
          hermKernelDaggerCompDeriv m j k (x - y) • u y) (𝓝[>] 0)
        (𝓝 (ClassicalAnalysis.dzbarComp m (hermTeodComp₂ m c Ω j u) x k - (if j = k then c / m else 0) • u x)) ∧
      ClassicalAnalysis.dzComp m (hermTeodComp₂ m c Ω j u) x k = ClassicalAnalysis.dzComp m (hermTeodComp₂ m c Ω k u) x j :=
  ⟨sum_dzbar_hermTeodComp₂ hm hΩ hu hui hx c, tendsto_hermTeodComp₂ hm hΩ hu hui hx c j k,
    dz_hermTeodComp₂_comm hm hΩ hu hui hx c j k⟩

/-- **[BDeSLES09, §4], p. 10**, corrected: `𝒞^{(1)}_{∂Ω} = ½(−1)^{n(n+1)/2}(2i)ⁿ(C_{∂Ω} + C|_{∂Ω})
= ∫_{∂Ω} (𝓔(W − Z) dσ_W − 𝓔†(W − Z) dσ_W†)(·)` and `𝒞^{(2)}_{∂Ω} = ½(−1)^{n(n+1)/2}(2i)ⁿ(C| − C)
= ∫_{∂Ω} (𝓔†(W − Z) dσ_W − 𝓔(W − Z) dσ_W†)(·)`. -/
theorem section_4_cauchy {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    (hermCauchyB₁ D g Y = (hermConst n / 2) • (cCauchyB D g Y + cCauchyBJ D g Y) ∧
      hermCauchyB₂ D g Y = (hermConst n / 2) • (cCauchyBJ D g Y - cCauchyB D g Y)) ∧
    hermCauchyB₁ D g Y = hIntegral D (fun ζ => (hermKernel (𝔢 ζ - Y) * hermSurface D ζ -
      hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) ∧
    hermCauchyB₂ D g Y = hIntegral D (fun ζ => (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ -
      hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) :=
  ⟨hermCauchyB_eq hsub hg hY, hermCauchyB₁_eq_integral D g Y, hermCauchyB₂_eq_integral D g Y⟩

/-- **[BDeSLES09, §4], p. 10**: `dσ_W = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_Y − i dσ_{Y|}) = Σⱼ 𝔣ⱼ† dŵⱼ` and,
corrected, `dσ_W† = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_Y + i dσ_{Y|}) = Σⱼ 𝔣ⱼ dŵⱼᶜ`. -/
theorem section_4_surface (N : ℕ) :
    surfZ (N := N) = ∑ j, lmulF (hermWittDagger j) (dzHat j) ∧
      surfZDagger (N := N) = ∑ j, lmulF (hermWitt j) (dzcHat j) :=
  ⟨surfZ_eq_sum, surfZDagger_eq_sum⟩

/-- **[BDeSLES09, Theorem 8], p. 11 (Hermitean Borel–Pompeiu formula)**: in `Ω⁺`,
(i) `𝒞^{(1)}[g] + 𝒯^{(1)}[∂_W g] + 𝒯^{(2)}[∂_W† g] = (−1)^{n(n+1)/2}(2i)ⁿ g`;
(ii) `𝒞^{(2)}[g] + 𝒯^{(1)}[∂_W† g] + 𝒯^{(2)}[∂_W g] = 0`. -/
theorem theorem_8 {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) {Y : 𝔼}
    (hY : Y ∈ domainInner D) :
    hermCauchyB₁ D g Y + hermTeod₁ (domainInner D) (hDiracZ g) Y +
        hermTeod₂ (domainInner D) (hDiracZDagger g) Y = hermConst n • g Y ∧
      hermCauchyB₂ D g Y + hermTeod₁ (domainInner D) (hDiracZDagger g) Y +
        hermTeod₂ (domainInner D) (hDiracZ g) Y = 0 :=
  hermBorelPompeiu hU hsub hg hY

/-- **[BDeSLES09, Theorem 9], p. 11 (Hermitean Cauchy integral formula)**: for `g` h-monogenic in
`Ω⁺` and of class `C¹` near `closure Ω⁺`, `∫_{∂Ω} 𝓔(W − Z) dΣ G₀(W) = (−1)^{n(n+1)/2}(2i)ⁿ G₀(Z)`,
on first rows. -/
theorem theorem_9 {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} {Y : 𝔼} (hY : Y ∈ domainInner D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y = (hermConst n • g Y, 0) := by
  simpa [hY] using matrixCauchy_eq_of_hMonogenic (Or.inl hY) hU hsub hg hmon

/-- **[BDeSLES09, Theorem 10], p. 11 (Hermitean Clifford–Koppelman formulae)**: for `f` of class
`C¹` near `closure Ω⁺` and `Z ∈ Ω⁺`,
`(−1)^{n(n+1)/2}(2i)ⁿ f(Z) = ∫_{∂Ω} 𝓔(W − Z) dσ_W f − ∫_Ω 𝓔(W − Z) ∂_W f dW − ∂_Z ∫_Ω 𝓔(W − Z) f dW
= −∫_{∂Ω} 𝓔†(W − Z) dσ_W† f − ∫_Ω 𝓔†(W − Z) ∂_W† f dW − ∂_{Z†} ∫_Ω 𝓔†(W − Z) f dW`. -/
theorem theorem_10 {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸} (hf : PartsContDiffOn f U) {Y : 𝔼}
    (hY : Y ∈ domainInner D) :
    hermConst n • f Y = hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ * f (𝔢 ζ)) -
        hVolW D (fun x => hermKernel (x - Y) * hDiracZ f x) -
        hDiracZ (fun Z => hVolW D (fun x => hermKernel (x - Z) * f x)) Y ∧
      hermConst n • f Y =
        -hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * f (𝔢 ζ)) -
        hVolW D (fun x => hermKernelDagger (x - Y) * hDiracZDagger f x) -
        hDiracZDagger (fun Z => hVolW D (fun x => hermKernelDagger (x - Z) * f x)) Y :=
  ⟨hermKoppelman hU hsub hf hY, hermKoppelman_dagger hU hsub hf hY⟩

/-! ## §5: Special cases (pp. 11–12) -/

/-- **[BDeSLES09, (12)], p. 12**, corrected: for `f = u 𝔣₁† ⋯ 𝔣ₙ† I`, `∂_Z f = 0` and
`∂_{Z†} f = Σₖ 𝔣ₖ (∂_{zₖᶜ}u) 𝔣₁† ⋯ 𝔣ₙ† I` (printed with `∂_{zₖ}u`, refuted in
`equation_12_printed`); `f` is h-monogenic iff `u` is holomorphic. -/
theorem equation_12 {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    (hDiracZ (fun y => φ y • topSpinor n) x = 0 ∧
      hDiracZDagger (fun y => φ y • topSpinor n) x =
        ∑ j, dzbar n φ x j • ((𝔖).witt j * topSpinor n)) ∧
    ((hDiracZ (fun y => φ y • topSpinor n) x = 0 ∧
      hDiracZDagger (fun y => φ y • topSpinor n) x = 0) ↔ ∀ j, dzbar n φ x j = 0) :=
  ⟨hDiracZ_smul_topSpinor hφ, hMonogenic_smul_topSpinor_iff' hφ⟩

/-- **[BDeSLES09, §5], p. 12 (the Bochner–Martinelli formula for smooth functions)**, corrected:
`(−1)^{n(n+1)/2}(2i)ⁿ u(Z) = −(2/a_{2n}) ∫_{∂Ω} Σⱼ (wⱼᶜ − zⱼᶜ)/ρ^{2n} dŵⱼᶜ u
− (2/a_{2n}) ∫_Ω Σⱼ (wⱼᶜ − zⱼᶜ)/ρ^{2n} ∂_{wⱼᶜ}u dW` (printed without `(2i)ⁿ`). -/
theorem section_5_smooth {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U) {Y : 𝔼}
    (hY : Y ∈ domainInner D) :
    hermConst n * φ Y = (∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure) -
      hermConst n * ∫ x in domainInner D, bmVol φ Y x :=
  bochnerMartinelli_smooth hU hsub hφ hY

/-- **[BDeSLES09, §5], p. 12, the second identity**: for `j ≠ k`, `∫_{∂Ω} (u/ρ^{2n})((wⱼ − zⱼ) dŵₖᶜ
− (wₖ − zₖ) dŵⱼᶜ) + ∫_Ω ((wⱼ − zⱼ)∂_{wₖᶜ}u − (wₖ − zₖ)∂_{wⱼᶜ}u)/ρ^{2n} dW = 0`, with the common
factor `2/a_{2n}`. -/
theorem section_5_second {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U) {Y : 𝔼}
    (hY : Y ∈ domainInner D) (j k : Fin (n + 1)) :
    (∫ ζ, hermRadial (𝔢 ζ - Y) * φ (𝔢 ζ) *
        (zC n j (𝔢 ζ - Y) * dzcN D k ζ - zC n k (𝔢 ζ - Y) * dzcN D j ζ) ∂D.surfaceMeasure) +
      hermConst n * ((∫ x in domainInner D, bmVolPair φ Y j k x) -
        ∫ x in domainInner D, bmVolPair φ Y k j x) = 0 :=
  bochnerMartinelli_pair hU hsub hφ hY j k

/-- **[BDeSLES09, §5], p. 12 (the Bochner–Martinelli formula for holomorphic functions)**,
corrected: `(−1)^{n(n+1)/2}(2i)ⁿ u(Z) = −(2/a_{2n}) ∫_{∂Ω} Σⱼ (wⱼᶜ − zⱼᶜ)/ρ^{2n} dŵⱼᶜ u(W)`. -/
theorem section_5_holomorphic {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hermConst n * φ Y = ∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure :=
  bochnerMartinelli_holomorphic hU hsub hφ hhol hY

/-- **[BDeSLES09, §5], p. 12 (the second special case)**, corrected: for `g = u 𝔣₁ ⋯ 𝔣ₙ K`,
`K = 𝔣₁†𝔣₁ ⋯ 𝔣ₙ†𝔣ₙ`, `∂_{Z†} g = 0` and `∂_Z g = Σₖ 𝔣ₖ† (∂_{zₖ}u) 𝔣₁ ⋯ 𝔣ₙ K` (printed with
`∂_{zₖᶜ}u`); `g` is h-monogenic iff `u` is antiholomorphic. -/
theorem section_5_second_case {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    (hDiracZDagger (fun y => φ y • bottomSpinor n) x = 0 ∧
      hDiracZ (fun y => φ y • bottomSpinor n) x =
        ∑ j, dzh n φ x j • ((𝔖).wittDagger j * bottomSpinor n)) ∧
    ((hDiracZ (fun y => φ y • bottomSpinor n) x = 0 ∧
        hDiracZDagger (fun y => φ y • bottomSpinor n) x = 0) ↔ ∀ j, dzh n φ x j = 0) :=
  ⟨hDiracZ_smul_bottomSpinor hφ, hMonogenic_smul_bottomSpinor_iff hφ⟩

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSLES09, §3], p. 6, as printed**: with `β = ½Σⱼ(1 − i eⱼe_{n+j})` the formula for `∂_X E|`
fails. -/
theorem section_3_beta_printed {m : ℕ} (hm : 0 < m) :
    diracD (twistedFundamentalSolutionD m) ≠
      (-(Complex.I / m)) • lmulD ((2 : ℂ) • spinEulerPrintedD m - (m : ℂ) • 1) (deltaD _) +
        (((m + m : ℕ) / sphereArea (m + m) : ℝ) : ℂ) • fpXXJ m -
        (2 * Complex.I / sphereArea (m + m)) •
          lmulD ((2 : ℂ) • spinEulerPrintedD m - (m : ℂ) • 1) (distT (m + m) (-((m + m : ℕ) : ℂ))) :=
  diracD_twistedFundamentalSolutionD_ne_printed hm

/-- **[BDeSLES09, §4], p. 10, as printed**: `dσ_W† = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_Y − i dσ_{Y|})`, the
line of `dσ_W` repeated, is false. -/
theorem section_4_surface_printed :
    ¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))),
      ζ ∈ D.boundary → hermSurfaceDagger D ζ = hermSurface D ζ :=
  hermSurfaceDagger_ne_printed

/-- **[BDeSLES09, Theorem 8 (i)], p. 11, as printed**, with the printed
`𝒞^{(1)} = (−1)^{n(n+1)/2}(2i)ⁿ(C + C|)` of p. 10, is false: the factor is `½(−1)^{n(n+1)/2}(2i)ⁿ` (`section_4_cauchy`). -/
theorem theorem_8_printed :
    ¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸), PartsContDiffOn g univ →
      ∀ Y ∈ domainInner D, hermConst n • (cCauchyB D g Y + cCauchyBJ D g Y) +
        hermTeod₁ (domainInner D) (hDiracZ g) Y + hermTeod₂ (domainInner D) (hDiracZDagger g) Y =
          hermConst n • g Y :=
  hermBorelPompeiu_printed

/-- **[BDeSLES09, (12)], p. 12, as printed**: `∂_{Z†} f = Σₖ 𝔣ₖ(∂_{zₖ}u) 𝔣₁† ⋯ 𝔣ₙ† I` is false. -/
theorem equation_12_printed :
    ¬ ∀ (φ : 𝔼 → ℂ) (x : 𝔼), DifferentiableAt ℝ φ x →
      hDiracZDagger (fun y => φ y • topSpinor n) x = ∑ j, dzh n φ x j • ((𝔖).witt j * topSpinor n) :=
  hDiracZDagger_smul_topSpinor_ne_printed

/-- **[BDeSLES09, §5], p. 12, as printed**: the Bochner–Martinelli formulae with left-hand side
`(−1)^{n(n+1)/2} u(Z)` are false (the factor `(2i)ⁿ` of `dW` is missing). -/
theorem section_5_printed :
    (¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (φ : 𝔼 → ℂ), ContDiffOn ℝ 1 φ univ →
      ∀ Y ∈ domainInner D, (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
        (∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure) -
          hermConst n * ∫ x in domainInner D, bmVol φ Y x) ∧
    ¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (φ : 𝔼 → ℂ), ContDiffOn ℝ 1 φ univ →
      (∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) →
      ∀ Y ∈ domainInner D, (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
        ∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure :=
  ⟨bochnerMartinelli_smooth_printed, bochnerMartinelli_holomorphic_printed⟩

/-- **[BDeSLES09, §5], p. 12, as printed**: `∂_Z g = Σₖ 𝔣ₖ†(∂_{zₖᶜ}u) 𝔣₁ ⋯ 𝔣ₙ K` is false. -/
theorem section_5_second_case_printed :
    ¬ ∀ (φ : 𝔼 → ℂ) (x : 𝔼), DifferentiableAt ℝ φ x →
      hDiracZ (fun y => φ y • bottomSpinor n) x =
        ∑ j, dzbar n φ x j • ((𝔖).wittDagger j * bottomSpinor n) :=
  hDiracZ_smul_bottomSpinor_ne_printed

end CliffordAnalysis.BDeSLES09
