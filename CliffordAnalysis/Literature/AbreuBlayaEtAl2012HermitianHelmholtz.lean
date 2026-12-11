/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzPompeiu

/-!
# [ABBDeSS12b]: Boundary value problems associated to a Hermitian Helmholtz equation

R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, "Boundary value problems
associated to a Hermitian Helmholtz equation," *J. Math. Anal. Appl.* **389**(2) (2012), 1268–1279,
doi:10.1016/j.jmaa.2012.01.006 (bibliographic data from Crossref). Read on the authors' preprint in
the corpus (20 pp., dated 2012-01-03), whose page numbers the docstrings cite. §2 (pp. 3–7):
h-monogenic and H-monogenic functions, Definitions 1–2, `𝒟_{(Z,Z†)}`, `𝓔`, Theorems 1–4,
Corollary 1, Remark 1. §3 (pp. 7–9): the Helmholtz equation (2), the constants (3), the
factorizations (4)–(5) with (6). §4 (pp. 9–14): `θ_k`, `E_k`, `E|_k`, (7)–(8), Remark 2, `𝓔_K`,
(9), Definitions 3–4, Propositions 1–5, `P^±_K`, Theorem 5, Corollary 2, Remark 3 with Theorem 6,
Theorem 7, Remark 4. §5 (pp. 14–16): the Riemann problem (11), Theorem 8, (13)–(16), Theorem 9,
Remark 5.

The setting: `ℝ^{2n}`, the paper's `n ≥ 1` written `n + 1` (dimension `n + 1 + n + 1`) for the
smooth function theory and `n` (dimension `n + n`) for distributions, `k` real; a circulant matrix
`[[g₁, g₂], [g₂, g₁]]` is its first row `(g₁, g₂)`; on matrix distributions `𝒟_{(Z,Z†)}` is
`hermMatDiracD`, `𝒦` is `hermMatKD`, `𝒟^𝒦 = 𝒟 + 𝒦` is `hermMatDiracKD`, `(𝒟^𝒦)†` is
`hermMatDiracKDaggerD`, `Δ + k²` is `helmholtzD` (`hermMatHelmholtzD` on matrices); the
boundary value calculus of §§4–5 is a `ClassicalAnalysis.RiemannCalculus`; the constant
`(−1)^{n(n+1)/2}(2i)ⁿ` is `hermConst n`.

Where the formal statement departs from the paper:

* **the analytic background is a hypothesis**: the Hölder space `C^{0,ν}(Γ)`, the boundary values
  `[·]^±`, the Cauchy integrals `C_Γ`, `C^K_Γ`, the Teodorescu transform `T^K_Ω` and the Hilbert
  transform `H_Γ` on it are the fields of a `ClassicalAnalysis.RiemannCalculus`, whose hypotheses are
  what the paper quotes or takes from the case `k = 0`: Theorems 3–4 for `C_Γ`, `H_Γ` (from
  Abreu Blaya et al., *Bound. Value Probl.* 2008); the weakly singular part `W = ∫_Γ (𝓔_K − 𝓔)N ·`
  compact and continuous across `Γ` (Mikhlin–Prößdorf, through the asymptotics (7)–(8) quoted from
  Mitrea); the operator forms on `C^{0,ν}(Γ)` of Propositions 1 and 3 (`proposition_1_calculus`,
  `proposition_3_calculus`), which are proved for smooth functions (`proposition_1`,
  `proposition_3`); the Cauchy formulae for null solutions of `𝒟^𝒦` continuous up to
  `Γ`, in `Ω⁺` and, vanishing at infinity, in `Ω⁻`, which the paper uses in "we may assume the
  solution of (11) to be of the form (13)" and in the uniqueness of Theorem 8; the factorization
  (4)–(5), which is proved for the matrix operators on distributions (`equation_4_5`). Proposition 2,
  Proposition 5, Theorem 5, Corollary 2 and Theorems 7–9 are proved from them; a model shows the
  hypotheses consistent (`section_5_model`);
* **Propositions 1–3 for smooth functions** (`proposition_1`, `proposition_2`, `proposition_3`):
  `θ_k = −g(|X|)/σ` with `g` the singular solution of the radial Helmholtz equation on `(0, ∞)`
  (`helmRadial`) stands for the paper's Hankel formula; any fundamental solution serves, and this one
  comes with the behaviour at the origin the proofs use (`rⁿ g'(r) → −1`, `rⁿ g(r) → 0`, `n = 2n − 1`
  for the paper's `n`), (7)–(8) not being needed in this form. The kernel of `C^K_Γ` and `T^K_Ω` is
  read as `−𝓔_K(V − Z)` (`section_4_operator_kernel`): the printed `𝓔_K(Z − V)` agrees with it for
  `k = 0`, where `𝓔` is odd, but for `k ≠ 0` the scalar part `−kθ_k` of `𝓔_K` is even and with the
  printed kernel the Borel–Pompeiu formula and Proposition 3 hold for `𝒟^{−𝒦}` instead (not refuted
  in Lean). Proposition 1 is stated for `G₁₂` of class `C¹` near `closure Ω⁺` on a smooth domain,
  Proposition 3 for `G₁₂` of class `C¹` on a bounded open `Ω` and bounded there (the paper's
  `C(Ω̄)`), with `T^K_Ω` on first rows through the Teodorescu transforms of `∂_X + k` and
  `∂_{X|} + k` (`helmMatTeod`), and `0` off `closure Ω`;
* the recalled Theorems 1–2 and Corollary 1 are stated for the library's smooth function theory
  (`C¹` functions near `closure Ω⁺`, Theorem 2 for `C¹` integrable functions on an open set and
  `Ω⁻` any open set disjoint from it), Theorems 3–4 on `L²(Γ)` with the boundary values of
  [BDKDeS08] (the paper's `C^{0,ν}(Γ)` enters through the calculus);
* on distributions `θ_k` is any fundamental solution of `Δ + k²` (the paper's Hankel formula, its
  asymptotics (7)–(8), local integrability and decay at infinity are quoted from Garnir, Mitrea and
  McIntosh–Mitrea and not stated);
* `H^K_Γ` is normalized as `H_Γ + (2/c)W`, so that the boundary values are `c(±½ + ½H^K_Γ)`
  (Proposition 5) and `(H^K_Γ)² = 1` (Theorem 5); the printed `2∫_Γ 𝓔_K N ·` carries the constant
  factor of `N`, which the paper leaves unspecified ("up to a constant factor"). `P⁻_K` is the limit
  from `Ω⁻`, so the "mutually complementary projection operators" of p. 13 are `P⁺_K − P⁻_K = c`,
  `(P⁺_K)² = cP⁺_K`, `(P⁻_K)² = −cP⁻_K`, `P^±_K P^∓_K = 0`;
* the proof of Theorem 5 ("`H^K_Γ` coincides with `H_Γ` up to a compact operator") gives the bound;
  the involution is proved from `(P⁺_K)² = cP⁺_K`, i.e. from the Cauchy formula in `Ω⁺`;
* Theorem 6 is stated for any normed space (`L^p(Γ)` with `H_Γ` and `W` bounded); the constant is
  not tracked in `p`;
* Proposition 4 is proved from Rellich's lemma (Remark 2) taken as a hypothesis on a class `Dec`
  of decaying distributions; with the printed decay `O(|X|^{−(2n−1)/2})` Rellich's lemma fails
  (`|X|^{1−n} J_{n−1}(k|X|)` is an entire solution with that decay), so `Dec` is to be read as the
  class in which it holds (`o(|X|^{−(2n−1)/2})`, or a radiation condition);
* Theorem 7: the regularity clause "`G ∈ C¹(Ω̄)`" of the equivalence is not tracked;
* Theorem 8: the constant matrix `G` lies in the commutative ring `A` of constant circulant matrices
  that commute with `𝒟^𝒦`, `C^K_Γ` and the boundary values (complex entries), as the proof's "(12)
  belongs to `HM^𝒦(Ω^±)`" and its uniqueness argument use; uniqueness is proved by the Cauchy
  formulae rather than Proposition 4;
* Theorem 9: `C^{0,ν}(Γ)` is a complete normed ring (`‖GΦ‖ ≤ ‖G‖‖Φ‖`, as the proof uses), and
  `‖c‖ ≥ 1` (`‖hermConst n‖ = 2^{n+1}`), so that `c_Γ‖G − 1‖ < 1` makes the corrected `χ_K` a
  contraction;
* not stated: §1; the recalled §2 basics proved where they first appeared ([BDKDeS08],
  [BDKDeSPS09], [BDeSLES09]); Remark 1, Remark 3's text and Remark 5 (the `L^p` versions, which the
  paper only announces), Remark 4 (forthcoming work); the remark that `𝓔_K`, `𝓔*_K` are not
  fundamental solutions of `∂_Z + K`, `∂_{Z†} − K†`.

The section *Errata* states the printed forms the library refutes (`decisions.md` D25):
Proposition 1 with `𝒟` for `𝒟^𝒦` (p. 11), the matrix `𝓔_K − 𝓔` in the proof of Proposition 5
(p. 12; it is its negative), the solution (12) of Theorem 8 (p. 14; it is `c⁻¹ X C^K_Γ[G⁻¹F]`), the
jump `φ = [Φ]⁺ − [Φ]⁻` and the equation (15) (p. 15; they are `cφ = …`).

This file is [ABBDeSS12b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set ClassicalAnalysis

open Classical

open scoped TensorProduct

namespace CliffordAnalysis.ABBDeSS12b

/-! ## §2: the Hermitean Clifford analysis setting ([ABBDeSS12b, §2], pp. 3–7) -/

section Smooth

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-- **[ABBDeSS12b, Definition 1], p. 4**: `g` is h-monogenic, `∂_Z g = 0 = ∂_{Z†} g`, iff
`∂_X g = 0 = ∂_{X|} g`. -/
theorem definition_1 (g : 𝔼 → 𝔸) (x : 𝔼) :
    (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) ↔ (cDirac g x = 0 ∧ cDiracJ g x = 0) :=
  (cDirac_eq_zero_and_iff g x).symm

/-- **[ABBDeSS12b, Definition 2], p. 5**: `G₁₂ = [[g₁, g₂], [g₂, g₁]]` is (left) H-monogenic iff
`𝒟_{(Z,Z†)} G₁₂ = O`, i.e. `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`. -/
theorem definition_2 (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 :=
  Iff.rfl

/-- **[ABBDeSS12b, §2], p. 5**: `G₀ = diag(g)` is H-monogenic iff `g` is h-monogenic. -/
theorem section_2_G0 (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g 0 x ↔ (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) := by
  simp [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero]

/-- **[ABBDeSS12b, Theorem 1], p. 6 (Borel–Pompeiu), `Y ∈ Ω⁺`**:
`C_Γ G₁₂(Y) + T_Ω 𝒟 G₁₂(Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, with `C_Γ` (1) and
`T_Ω F₁₂ = −∫_Ω 𝓔(Z − V) F₁₂ dW(Z, Z†)`, for `C¹` functions near `closure Ω⁺`. -/
theorem theorem_1_inner (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) :=
  hermCauchyPompeiu_inner hY hU hsub hg₁ hg₂

/-- **[ABBDeSS12b, Theorem 1], p. 6, `Y ∈ Ω⁻`**: `C_Γ G₁₂(Y) + T_Ω 𝒟 G₁₂(Y) = O`. -/
theorem theorem_1_outer (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainOuter D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 :=
  hermCauchyPompeiu_outer hY hU hsub hg₁ hg₂

/-- **[ABBDeSS12b, Corollary 1], p. 7 (Cauchy formula)**: for `G₁₂` H-monogenic,
`C_Γ G₁₂(Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` in `Ω⁺`, `O` in `Ω⁻`. -/
theorem corollary_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hmon : ∀ x ∈ domainInner D, IsHMonogenicAt g₁ g₂ x) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then (hermConst n • g₁ Y, hermConst n • g₂ Y) else 0 :=
  matrixCauchy_eq_of_isHMonogenicAt hY hU hsub hg₁ hg₂ hmon

/-- **[ABBDeSS12b, Theorem 2], p. 7, `Y ∈ Ω⁺`**:
`𝒟_{(Z,Z†)} T_Ω G₁₂(Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, for `C¹` integrable `G₁₂` on an open set. -/
theorem theorem_2_inner {Ω : Set 𝔼} (hΩ : IsOpen Ω) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ Ω) (hg₂ : PartsContDiffOn g₂ Ω) (hi₁ : PartsIntegrableOn g₁ Ω)
    (hi₂ : PartsIntegrableOn g₂ Ω) {Y : 𝔼} (hY : Y ∈ Ω) :
    (hDiracZ (hermMatTeod Ω g₁ g₂).1 Y + hDiracZDagger (hermMatTeod Ω g₁ g₂).2 Y,
        hDiracZDagger (hermMatTeod Ω g₁ g₂).1 Y + hDiracZ (hermMatTeod Ω g₁ g₂).2 Y) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) :=
  hermMatTeod_spec hΩ hg₁ hg₂ hi₁ hi₂ hY

/-- **[ABBDeSS12b, Theorem 2], p. 7, `Y ∈ Ω⁻`**: `𝒟_{(Z,Z†)} T_Ω G₁₂(Y) = O`, `Ω⁻` any open set
disjoint from `Ω`. -/
theorem theorem_2_outer {Ω Ω₀ : Set 𝔼} (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀) (hd : Disjoint Ω Ω₀)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω) (hg₂ : PartsContDiffOn g₂ Ω)
    (hi₁ : PartsIntegrableOn g₁ Ω) (hi₂ : PartsIntegrableOn g₂ Ω) {Y : 𝔼} (hY : Y ∈ Ω₀) :
    (hDiracZ (hermMatTeod Ω g₁ g₂).1 Y + hDiracZDagger (hermMatTeod Ω g₁ g₂).2 Y,
        hDiracZDagger (hermMatTeod Ω g₁ g₂).1 Y + hDiracZ (hermMatTeod Ω g₁ g₂).2 Y) = 0 :=
  hermMatTeod_spec_outer hΩ hΩ₀ hd hg₁ hg₂ hi₁ hi₂ hY

/-- **[ABBDeSS12b, Theorem 3], p. 7 (Plemelj–Sokhotski), `Ω⁺`**, on `L²(Γ)` with the boundary values
of [BDKDeS08]: `lim C_Γ[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ(½G₁₂ + ½𝐇_Γ G₁₂)`. -/
theorem theorem_3_inner (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).1) (pairOf (matPPlus D G)).1 ∧
      HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).2) (pairOf (matPPlus D G)).2 := by
  rw [(matPPlus_boundaryValue G).1, (matPPlus_boundaryValue G).2]
  exact hasInnerBoundaryValue_matrixCauchyL2 G

/-- **[ABBDeSS12b, Theorem 3], p. 7, `Ω⁻`**:
`lim C_Γ[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ(−½G₁₂ + ½𝐇_Γ G₁₂)`. -/
theorem theorem_3_outer (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    (HasOuterBoundaryValue D (reF fun Y => (matrixCauchyL2 D G Y).1)
        (pairOf (-(pairOf (matPMinus D G)).1)).1 ∧
      HasOuterBoundaryValue D (imF fun Y => (matrixCauchyL2 D G Y).1)
        (pairOf (-(pairOf (matPMinus D G)).1)).2) ∧
    (HasOuterBoundaryValue D (reF fun Y => (matrixCauchyL2 D G Y).2)
        (pairOf (-(pairOf (matPMinus D G)).2)).1 ∧
      HasOuterBoundaryValue D (imF fun Y => (matrixCauchyL2 D G Y).2)
        (pairOf (-(pairOf (matPMinus D G)).2)).2) := by
  rw [(matPMinus_boundaryValue G).1, (matPMinus_boundaryValue G).2]
  exact hasOuterBoundaryValue_matrixCauchyL2 G

/-- **[ABBDeSS12b, Theorem 4], p. 7**, on `L²(Γ)`: the Hermitean Hilbert transform `𝐇_Γ` is
bounded, `‖𝐇_Γ G₁₂‖ ≤ c_Γ ‖G₁₂‖`, and an involution, `𝐇_Γ² = 𝟏₀`. -/
theorem theorem_4 (D : SmoothDomain (n + 1 + n + 1)) :
    ∃ C : ℝ, ∀ G : HermMatL2 D, ‖(matrixHilbertData D).H G‖ ≤ C * ‖G‖ ∧
      (matrixHilbertData D).H ((matrixHilbertData D).H G) = G :=
  ⟨_, fun G => ⟨((matrixHilbertData D).H).le_opNorm G, (matrixHilbertData D).H_H G⟩⟩

end Smooth

section Distributions

variable {n : ℕ}

local notation "𝒟'" => CliffordDist (n + n)

/-- **[ABBDeSS12b, §2], p. 5**: `𝒟_{(Z,Z†)} 𝓔 = δ` for `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]`,
`𝓔 = −(E + iE|)`, `𝓔† = E − iE|`. -/
theorem section_2_fundamental (hn : 0 < n) :
    hermMatDiracD n (hermKernelD n, hermKernelDaggerD n) = (deltaD _, 0) :=
  hermMatDiracD_hermKernelD hn

/-! ## §3: the matricial Helmholtz equation ([ABBDeSS12b, §3], pp. 7–9) -/

/-- **[ABBDeSS12b, (2)], p. 7**: the Helmholtz operator `Δ₂ₙ g + k² g`. -/
theorem equation_2 (k : ℝ) (T : 𝒟') : helmholtzD n k T = lapD T + ((k : ℂ) ^ 2) • T :=
  helmholtzD_apply k T

/-- **[ABBDeSS12b, (3)], p. 8**: `K = −¼(k − ik)`, `K† = −¼(k + ik)` = `K̄`, with `8KK† = k²` and
`K² + K†² = 0`. -/
theorem equation_3 (k : ℝ) :
    helmholtzKDagger k = (starRingEnd ℂ) (helmholtzK k) ∧
      8 * (helmholtzK k * helmholtzKDagger k) = (k : ℂ) ^ 2 ∧
      helmholtzK k ^ 2 + helmholtzKDagger k ^ 2 = 0 :=
  ⟨helmholtzKDagger_eq_conj k, eight_helmholtzK_mul k, helmholtzK_sq_add k⟩

/-- **[ABBDeSS12b, §3], p. 8**: `Δ₂ₙ + k² = 4[(∂_Z + K)(∂_{Z†} + K†) + (∂_{Z†} − K†)(∂_Z − K)]
= −(∂_X + k)(∂_X − k) = −(∂_{X|} + k)(∂_{X|} − k)`. -/
theorem section_3_factorization (k : ℝ) (T : 𝒟') :
    helmholtzD n k T = (4 : ℂ) • ((hDiracZD n (hDiracZDaggerD n T + helmholtzKDagger k • T) +
        helmholtzK k • (hDiracZDaggerD n T + helmholtzKDagger k • T)) +
      (hDiracZDaggerD n (hDiracZD n T - helmholtzK k • T) -
        helmholtzKDagger k • (hDiracZD n T - helmholtzK k • T))) ∧
    helmholtzD n k T = -(diracD (diracD T - (k : ℂ) • T) + (k : ℂ) • (diracD T - (k : ℂ) • T)) ∧
    helmholtzD n k T = -(twistedDiracD n (twistedDiracD n T - (k : ℂ) • T) +
      (k : ℂ) • (twistedDiracD n T - (k : ℂ) • T)) :=
  ⟨helmholtzD_eq_hermitean k T, helmholtzD_eq_dirac k T, helmholtzD_eq_twisted k T⟩

/-- **[ABBDeSS12b, §3], p. 8**: `4𝒟(𝒟)† = 4(𝒟)†𝒟 = Δ`, and H-monogenic matrix distributions are
harmonic. -/
theorem section_3_laplacian (T : 𝒟' × 𝒟') :
    ((4 : ℂ) • hermMatDiracD n (hermMatDiracDaggerD n T) = hermMatLapD n T ∧
      (4 : ℂ) • hermMatDiracDaggerD n (hermMatDiracD n T) = hermMatLapD n T) ∧
    (hermMatDiracD n T = 0 → hermMatLapD n T = 0) :=
  ⟨four_hermMatDiracD_dagger T, hermMatLapD_eq_zero⟩

/-- **[ABBDeSS12b, (6)], p. 8**: `𝒦 = [[K, −K†], [−K†, K]]` and `𝒦† = [[K†, −K], [−K, K†]]`, the
componentwise complex conjugate; `𝒦` is invertible for `k ≠ 0`. -/
theorem equation_6 (k : ℝ) (T : 𝒟' × 𝒟') :
    hermMatKD n k T = (helmholtzK k • T.1 - helmholtzKDagger k • T.2,
        -(helmholtzKDagger k • T.1) + helmholtzK k • T.2) ∧
      hermMatKDaggerD n k T = ((starRingEnd ℂ) (helmholtzK k) • T.1 -
          (starRingEnd ℂ) (helmholtzKDagger k) • T.2,
        -((starRingEnd ℂ) (helmholtzKDagger k) • T.1) + (starRingEnd ℂ) (helmholtzK k) • T.2) ∧
      (k ≠ 0 → hermMatKD n k T = 0 → T = 0) :=
  ⟨hermMatKD_apply k T, hermMatKDaggerD_eq_conj k T, fun hk => hermMatKD_eq_zero hk⟩

/-- **[ABBDeSS12b, (4)–(5)], p. 8**: `Δ + k²𝟏₀ = 4(𝒟_{(Z,Z†)} + 𝒦)((𝒟_{(Z,Z†)})† + 𝒦†)
= 4((𝒟_{(Z,Z†)})† + 𝒦†)(𝒟_{(Z,Z†)} + 𝒦)`. -/
theorem equation_4_5 (k : ℝ) (T : 𝒟' × 𝒟') :
    (4 : ℂ) • hermMatDiracKD n k (hermMatDiracKDaggerD n k T) = hermMatHelmholtzD n k T ∧
      (4 : ℂ) • hermMatDiracKDaggerD n k (hermMatDiracKD n k T) = hermMatHelmholtzD n k T :=
  four_hermMatDiracKD_dagger k T

/-- **[ABBDeSS12b, §3], p. 9**: the null solutions of `𝒟^𝒦` are special solutions of the matricial
Helmholtz equation. -/
theorem section_3_null_solutions {k : ℝ} {T : 𝒟' × 𝒟'} (h : hermMatDiracKD n k T = 0) :
    hermMatHelmholtzD n k T = 0 :=
  hermMatHelmholtzD_eq_zero h

/-! ## §4: function theory for `𝒟^𝒦` ([ABBDeSS12b, §4], pp. 9–14) -/

/-- **[ABBDeSS12b, §4], p. 9**: for a fundamental solution `θ_k` of `Δ + k²`,
`E_k = −(∂_X − k)θ_k` and `E|_k = −(∂_{X|} − k)θ_k` are fundamental solutions of `∂_X + k` and
`∂_{X|} + k`. -/
theorem section_4_fundamental {k : ℝ} {θ : 𝒟'} (hθ : helmholtzD n k θ = deltaD _) :
    diracD (helmE k θ) + (k : ℂ) • helmE k θ = deltaD _ ∧
      twistedDiracD n (helmEJ n k θ) + (k : ℂ) • helmEJ n k θ = deltaD _ :=
  ⟨(diracD_helmE k θ).trans hθ, (twistedDiracD_helmEJ k θ).trans hθ⟩

/-- **[ABBDeSS12b, §4], p. 10**: `𝓔_K = −(E_k + iE|_k) = 4(∂_{Z†} + K†)θ_k` and
`𝓔*_K = E_k − iE|_k = 4(∂_Z − K)θ_k`. -/
theorem section_4_kernels (k : ℝ) (θ : 𝒟') :
    helmKernelD n k θ = (4 : ℂ) • (hDiracZDaggerD n θ + helmholtzKDagger k • θ) ∧
      helmKernelStarD n k θ = (4 : ℂ) • (hDiracZD n θ - helmholtzK k • θ) :=
  ⟨helmKernelD_eq k θ, helmKernelStarD_eq k θ⟩

/-- **[ABBDeSS12b, §4], p. 10**: for `k = 0`, `𝓔_0 = 𝓔` and `𝓔*_0 = 𝓔†` (`θ` a fundamental
solution of the Laplacian with `−∂_Xθ = E`, `−∂_{X|}θ = E|`). -/
theorem section_4_k_zero {θ : 𝒟'} (hE : -diracD θ = fundamentalSolutionD (n + n))
    (hEJ : -twistedDiracD n θ = twistedFundamentalSolutionD n) :
    helmKernelD n 0 θ = hermKernelD n ∧ helmKernelStarD n 0 θ = hermKernelDaggerD n :=
  helmKernelD_zero hE hEJ

/-- **[ABBDeSS12b, (9)], p. 10**: `𝒟^𝒦 𝓔_K = δ` for `𝓔_K = [[𝓔_K, 𝓔*_K], [𝓔*_K, 𝓔_K]]`. -/
theorem equation_9 {k : ℝ} {θ : 𝒟'} (hθ : helmholtzD n k θ = deltaD _) :
    hermMatDiracKD n k (helmKernelD n k θ, helmKernelStarD n k θ) = (deltaD _, 0) :=
  hermMatDiracKD_helmKernelD_delta hθ

/-- **[ABBDeSS12b, proof of Proposition 5], p. 12**: the kernel of the weakly singular part,
`𝓔_K − 𝓔 = [[−(E_k − E) − i(E|_k − E|), (E_k − E) − i(E|_k − E|)], …]`. -/
theorem section_4_kernel_difference (k : ℝ) (θ : 𝒟') :
    helmKernelD n k θ - hermKernelD n = -(helmE k θ - fundamentalSolutionD _) -
        Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n) ∧
      helmKernelStarD n k θ - hermKernelDaggerD n = (helmE k θ - fundamentalSolutionD _) -
        Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n) :=
  helmKernelD_sub k θ

/-- **[ABBDeSS12b, Definition 3 and §4], pp. 10–11**, on matrix distributions: `𝒟^𝒦 G₁₂ = 0` iff
`(∂_Z + K)g₁ + (∂_{Z†} − K†)g₂ = 0 = (∂_{Z†} − K†)g₁ + (∂_Z + K)g₂` iff
`(∂_X + k)g₁ − (∂_X + k)g₂ = 0 = (∂_{X|} + k)g₁ + (∂_{X|} + k)g₂`. -/
theorem definition_3_distributions (k : ℝ) (T : 𝒟' × 𝒟') :
    (hermMatDiracKD n k T = 0 ↔
      (hDiracZD n T.1 + helmholtzK k • T.1) + (hDiracZDaggerD n T.2 - helmholtzKDagger k • T.2) = 0 ∧
        (hDiracZDaggerD n T.1 - helmholtzKDagger k • T.1) +
          (hDiracZD n T.2 + helmholtzK k • T.2) = 0) ∧
    (hermMatDiracKD n k T = 0 ↔
      (diracD T.1 + (k : ℂ) • T.1) - (diracD T.2 + (k : ℂ) • T.2) = 0 ∧
        (twistedDiracD n T.1 + (k : ℂ) • T.1) + (twistedDiracD n T.2 + (k : ℂ) • T.2) = 0) :=
  hermMatDiracKD_eq_zero_iff k T

/-- **[ABBDeSS12b, §4], p. 11**, on distributions: `𝒟^𝒦 G₀ = 0` iff `(∂_Z + K)g = 0 = (∂_{Z†} − K†)g`
iff `(∂_X + k)g = 0 = (∂_{X|} + k)g`. -/
theorem section_4_G0_distributions (k : ℝ) (T : 𝒟') :
    (hermMatDiracKD n k (T, 0) = 0 ↔
      hDiracZD n T + helmholtzK k • T = 0 ∧ hDiracZDaggerD n T - helmholtzKDagger k • T = 0) ∧
    (hermMatDiracKD n k (T, 0) = 0 ↔
      diracD T + (k : ℂ) • T = 0 ∧ twistedDiracD n T + (k : ℂ) • T = 0) :=
  hermMatDiracKD_diag_eq_zero_iff k T

/-- **[ABBDeSS12b, Proposition 4], p. 12 (Liouville)**: a null solution of `𝒟^𝒦` on `ℝ^{2n}` whose
entries decay vanishes, from Rellich's lemma (Remark 2) for the decay class `Dec`. -/
theorem proposition_4 {k : ℝ} (Dec : 𝒟' → Prop)
    (rellich : ∀ T, Dec T → helmholtzD n k T = 0 → T = 0) {T : 𝒟' × 𝒟'} (h1 : Dec T.1)
    (h2 : Dec T.2) (h : hermMatDiracKD n k T = 0) : T = 0 :=
  hermMatDiracKD_liouville Dec rellich h1 h2 h

end Distributions

section SmoothK

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)

/-- **[ABBDeSS12b, Definition 3], p. 10**: `G₁₂` is (left) Helmholtz H-monogenic iff
`𝒟^𝒦 G₁₂ = 0`, i.e. `(∂_X + k)g₁ − (∂_X + k)g₂ = 0 = (∂_{X|} + k)g₁ + (∂_{X|} + k)g₂`. -/
theorem definition_3 (k : ℝ) (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHelmholtzHMonogenicAt k g₁ g₂ x ↔
      (cDirac g₁ x + (k : ℂ) • g₁ x) - (cDirac g₂ x + (k : ℂ) • g₂ x) = 0 ∧
        (cDiracJ g₁ x + (k : ℂ) • g₁ x) + (cDiracJ g₂ x + (k : ℂ) • g₂ x) = 0 :=
  isHelmholtzHMonogenicAt_iff k g₁ g₂ x

/-- **[ABBDeSS12b, Definition 4], p. 11**: `g` is (left) Helmholtz h-monogenic,
`(∂_Z + K)g = 0 = (∂_{Z†} − K†)g`, iff `(∂_X + k)g = 0 = (∂_{X|} + k)g`; and `G₀ = diag(g)` is
Helmholtz H-monogenic iff `g` is Helmholtz h-monogenic. -/
theorem definition_4 (k : ℝ) (g : 𝔼 → 𝔸) (x : 𝔼) :
    (IsHelmholtzHermitianMonogenicAt k g x ↔
      cDirac g x + (k : ℂ) • g x = 0 ∧ cDiracJ g x + (k : ℂ) • g x = 0) ∧
    (IsHelmholtzHMonogenicAt k g 0 x ↔ IsHelmholtzHermitianMonogenicAt k g x) :=
  ⟨isHelmholtzHermitianMonogenicAt_iff k g x, isHelmholtzHMonogenicAt_diag_iff k g x⟩

end SmoothK

/-! ## §4: Propositions 1–3 for smooth functions ([ABBDeSS12b], pp. 11–12) -/

section SmoothPropositions

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-- **[ABBDeSS12b, §4, pp. 9–11], the kernels**: `𝓔_K = −(E_k + iE|_k)`, `𝓔*_K = E_k − iE|_k` for
the fundamental solution `E_k` of `∂_X + k` built from `θ_k = −g(|X|)/σ`; the kernel of `C^K_Γ` and
`T^K_Ω` is `−𝓔_K(V − Z) = −(E'_k + iE'|_k)(Z − V)`, `E'_k(X) = −E_k(−X)`. -/
theorem section_4_operator_kernel (k : ℝ) (Y x : 𝔼) :
    -helmKernel n k (Y - x) = -((1 : ℂ) ⊗ₜ helmFundRefl n k (x - Y) +
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundRefl n k (x - Y)))) ∧
      -helmKernelStar n k (Y - x) = (1 : ℂ) ⊗ₜ helmFundRefl n k (x - Y) -
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundRefl n k (x - Y))) :=
  neg_helmKernel_sub k Y x

/-- **[ABBDeSS12b, Proposition 1], p. 11 (Borel–Pompeiu)**, with `𝒟^𝒦` for the printed `𝒟`: for
`G₁₂` of class `C¹` near `closure Ω⁺`, `C^K_Γ[G₁₂](Y) + T^K_Ω[𝒟^𝒦 G₁₂](Y)` is
`(−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` in `Ω⁺` and `0` in `Ω⁻`, on first rows. -/
theorem proposition_1 (D : SmoothDomain (n + 1 + n + 1)) (k : ℝ) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    (∀ Y ∈ domainInner D, helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) = (hermConst n • g₁ Y, hermConst n • g₂ Y)) ∧
    ∀ Y ∈ domainOuter D, helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) = 0 :=
  ⟨fun _ hY => helmCauchyPompeiu_inner D k hY hU hsub hg₁ hg₂,
    fun _ hY => helmCauchyPompeiu_outer D k hY hU hsub hg₁ hg₂⟩

/-- **[ABBDeSS12b, Proposition 2], p. 11 (Cauchy formula)**: for `G₁₂` of class `C¹` near
`closure Ω⁺` and Helmholtz H-monogenic in `Ω⁺`, `C^K_Γ[G₁₂]` is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω⁺`
and `0` in `Ω⁻`. -/
theorem proposition_2 (D : SmoothDomain (n + 1 + n + 1)) (k : ℝ) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    (∀ Y ∈ domainInner D, helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      (hermConst n • g₁ Y, hermConst n • g₂ Y)) ∧
    ∀ Y ∈ domainOuter D, helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y = 0 :=
  ⟨fun _ hY => helmMatrixCauchy_eq_of_isHelmholtzHMonogenicAt D k hY hU hsub hg₁ hg₂ hmon,
    fun _ hY => helmMatrixCauchy_eq_zero_of_isHelmholtzHMonogenicAt D k hY hU hsub hg₁ hg₂ hmon⟩

/-- **[ABBDeSS12b, Proposition 3], p. 12**: for `G₁₂` of class `C¹` on a bounded open `Ω` and
bounded there, `𝒟^𝒦 T^K_Ω[G₁₂]` is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω` and `0` off `closure Ω`, on
first rows. -/
theorem proposition_3 (k : ℝ) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) :
    (∀ x ∈ Ω, helmDiracRow n k (helmMatTeod n k Ω g₁ g₂).1 (helmMatTeod n k Ω g₁ g₂).2 x =
      (hermConst n • g₁ x, hermConst n • g₂ x)) ∧
    ∀ x ∉ closure Ω, helmDiracRow n k (helmMatTeod n k Ω g₁ g₂).1 (helmMatTeod n k Ω g₁ g₂).2 x = 0 :=
  ⟨fun x hx => by simpa [indicator_of_mem hx] using helmMatTeod_spec k hΩ hΩL hg₁ hg₂ hM₁ hM₂ (.inl hx),
    fun x hx => by simpa [indicator_of_notMem fun h => hx (subset_closure h), Prod.zero_eq_mk] using
      helmMatTeod_spec k hΩ hΩL hg₁ hg₂ hM₁ hM₂ (.inr hx)⟩

end SmoothPropositions

/-! ## §§4–5: the boundary value calculus -/

section Calculus

variable {A B Vp Vm : Type*} [CommRing A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup Vp] [Module ℂ Vp] [Module A Vp]
  [AddCommGroup Vm] [Module ℂ Vm] [Module A Vm] (S : RiemannCalculus A B Vp Vm)

/-- **[ABBDeSS12b, Proposition 1], p. 11, the operator form on `C^{0,ν}(Γ)`**:
`C^K_Γ[G₁₂] + T^K_Ω[𝒟^𝒦 G₁₂] = cG₁₂` in `Ω⁺`, `0` in `Ω⁻`, for `G₁₂ ∈ C¹(Ω̄)`, a field of the calculus
(for smooth functions: `proposition_1`). -/
theorem proposition_1_calculus {u : Vp} (hu : u ∈ S.dom) :
    S.Cp (S.bvp u) + S.Tp (S.Dp u) = S.c • u ∧ S.Cm (S.bvp u) + S.Tm (S.Dp u) = 0 :=
  ⟨S.borelPompeiu_plus u hu, S.borelPompeiu_minus u hu⟩

/-- **[ABBDeSS12b, Proposition 2], p. 11, the operator form**: for `G₁₂ ∈ C¹(Ω̄) ∩ HM^𝒦(Ω)`,
`C^K_Γ[G₁₂] = cG₁₂` in `Ω⁺`, `0` in `Ω⁻` (for smooth functions: `proposition_2`). -/
theorem proposition_2_calculus {u : Vp} (hu : u ∈ S.dom) (hD : S.Dp u = 0) :
    S.Cp (S.bvp u) = S.c • u ∧ S.Cm (S.bvp u) = 0 :=
  S.cauchy_of_dom hu hD

/-- **[ABBDeSS12b, Proposition 3], p. 12, the operator form**: `𝒟^𝒦 T^K_Ω[G₁₂] = cG₁₂` in `Ω⁺`,
`0` in `Ω⁻`, a field of the calculus (for smooth functions: `proposition_3`). -/
theorem proposition_3_calculus (u : Vp) : S.Dp (S.Tp u) = S.c • u ∧ S.Dm (S.Tm u) = 0 :=
  ⟨S.Dp_Tp u, S.Dm_Tm u⟩

/-- **[ABBDeSS12b, Proposition 5], p. 12 (Plemelj–Sokhotski)**:
`lim_{Y → U, Y ∈ Ω^±} C^K_Γ[G₁₂](Y) = c(±½G₁₂(U) + ½H^K_Γ[G₁₂](U))`. -/
theorem proposition_5 (g : B) :
    S.bvp (S.Cp g) = S.c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • S.hilbert g) ∧
      S.bvm (S.Cm g) = S.c • (-(1 / 2 : ℂ) • g + (1 / 2 : ℂ) • S.hilbert g) :=
  ⟨S.pPlus_eq g, S.pMinus_eq g⟩

/-- **[ABBDeSS12b, §4], p. 13**: `P^±_K` and the traces of `HM^𝒦(Ω^±)`: `P⁺_K − P⁻_K = c`,
`(P⁺_K)² = cP⁺_K`, `(P⁻_K)² = −cP⁻_K`, `P^±_K P^∓_K = 0`, `P⁺_K` (`P⁻_K`) is `c` (`−c`) on the
traces of the null solutions in `Ω⁺` (`Ω⁻`) and `0` on those in `Ω⁻` (`Ω⁺`). -/
theorem section_4_projections (g : B) :
    S.pPlus g - S.pMinus g = S.c • g ∧ S.pPlus (S.pPlus g) = S.c • S.pPlus g ∧
      S.pMinus (S.pMinus g) = -(S.c • S.pMinus g) ∧ S.pPlus (S.pMinus g) = 0 ∧
      S.pMinus (S.pPlus g) = 0 ∧
      (∀ u, S.Dp u = 0 → S.pPlus (S.bvp u) = S.c • S.bvp u ∧ S.pMinus (S.bvp u) = 0) ∧
      ∀ v, S.Dm v = 0 → S.pMinus (S.bvm v) = -(S.c • S.bvm v) ∧ S.pPlus (S.bvm v) = 0 :=
  ⟨S.pPlus_sub_pMinus g, S.pPlus_pPlus g, S.pMinus_pMinus g, S.pPlus_pMinus g, S.pMinus_pPlus g,
    fun _ hu => ⟨S.pPlus_bvp hu, S.pMinus_bvp hu⟩, fun _ hv => ⟨S.pMinus_bvm hv, S.pPlus_bvm hv⟩⟩

/-- **[ABBDeSS12b, Theorem 5], p. 13**: `H^K_Γ` is bounded on `C^{0,ν}(Γ)` and an involution. -/
theorem theorem_5 :
    (∃ C : ℝ, ∀ g, ‖S.hilbert g‖ ≤ C * ‖g‖) ∧ ∀ g, S.hilbert (S.hilbert g) = g :=
  ⟨S.exists_norm_hilbert_le, S.hilbert_hilbert⟩

/-- **[ABBDeSS12b, Corollary 2, (10)], p. 13**: `‖P⁻_K[G₁₂]‖_{ν,Γ} ≤ c_Γ ‖G₁₂‖_{ν,Γ}`. -/
theorem corollary_2 : ∃ C : ℝ, ∀ g, ‖S.pMinus g‖ ≤ C * ‖g‖ := S.exists_norm_pMinus_le

/-- **[ABBDeSS12b, Theorem 7], p. 14**: for `F₁₂ ∈ HM^𝒦(Ω)`, `J₁₂ = T^K G₁₂ + F₁₂` solves
`ΔJ₁₂ + k²J₁₂ = 0` iff `((𝒟_{(Z,Z†)})† + 𝒦†)G₁₂ = O`. -/
theorem theorem_7 {F : Vp} (hF : S.Dp F = 0) (G : Vp) :
    S.Lp (S.Tp G + F) = 0 ↔ S.Ddp G = 0 :=
  S.helmholtz_eq_zero_iff hF G

/-- **[ABBDeSS12b, (11)], p. 14**: the Riemann (transmission) problem `Φ ∈ HM^𝒦(Ω^±)`,
`[Φ]⁺ = G[Φ]⁻ + F` on `Γ`. -/
theorem equation_11 (G F : B) (Φp : Vp) (Φm : Vm) :
    S.IsRiemannSolution G F Φp Φm ↔
      S.Dp Φp = 0 ∧ S.Dm Φm = 0 ∧ S.bvp Φp = G * S.bvm Φm + F :=
  Iff.rfl

/-- **[ABBDeSS12b, Theorem 8], p. 14**: for a constant invertible `G`, (11) has a unique solution,
`Φ = c⁻¹ X C^K_Γ[G⁻¹F]` with `X = G` in `Ω⁺`, `X = 𝟏₀` in `Ω⁻`. -/
theorem theorem_8 (G : Aˣ) (F : B) :
    S.IsRiemannSolution (algebraMap A B G) F (S.c⁻¹ • ((G : A) • S.Cp (((G⁻¹ : Aˣ) : A) • F)))
        (S.c⁻¹ • S.Cm (((G⁻¹ : Aˣ) : A) • F)) ∧
      ∃! p : Vp × Vm, S.IsRiemannSolution (algebraMap A B G) F p.1 p.2 :=
  ⟨S.riemann_const G F, S.existsUnique_riemann_const G F⟩

/-- **[ABBDeSS12b, (13)–(14)], p. 15**: `Φ = C^K_Γ[φ]` solves (11) iff
`P⁺_K[φ] = G P⁻_K[φ] + F`; every solution is of the form (13), with `φ = c⁻¹([Φ]⁺ − [Φ]⁻)`. -/
theorem equation_13_14 (G F φ : B) {Φp : Vp} {Φm : Vm} (hp : S.Dp Φp = 0) (hm : S.Dm Φm = 0) :
    (S.IsRiemannSolution G F (S.Cp φ) (S.Cm φ) ↔ S.pPlus φ = G * S.pMinus φ + F) ∧
      S.Cp (S.c⁻¹ • (S.bvp Φp - S.bvm Φm)) = Φp ∧ S.Cm (S.c⁻¹ • (S.bvp Φp - S.bvm Φm)) = Φm :=
  ⟨S.riemann_cauchy_iff G F φ, S.eq_cauchy hp hm⟩

/-- **[ABBDeSS12b, (15)], p. 15**, corrected: `[C^K_Γ φ]⁺ − [C^K_Γ φ]⁻ = cφ`, and (14) is
`cφ = (G − 𝟏₀)P⁻_K[φ] + F`. -/
theorem equation_15 (G F φ : B) :
    S.bvp (S.Cp φ) - S.bvm (S.Cm φ) = S.c • φ ∧
      (S.pPlus φ = G * S.pMinus φ + F ↔ S.c • φ = (G - 1) * S.pMinus φ + F) :=
  ⟨S.jump φ, S.sie_iff G F φ⟩

/-- **[ABBDeSS12b, Theorem 9, (16)], p. 15**: if `c_Γ` is a constant of (10) and
`c_Γ ‖G − 𝟏₀‖_{ν,Γ} < 1`, the Riemann problem (11) has a unique solution. -/
theorem theorem_9 [CompleteSpace B] (G F : B) {cΓ : ℝ} (hcΓ : ∀ g, ‖S.pMinus g‖ ≤ cΓ * ‖g‖)
    (h : cΓ * ‖G - 1‖ < 1) : ∃! p : Vp × Vm, S.IsRiemannSolution G F p.1 p.2 :=
  S.existsUnique_riemann G F hcΓ h

end Calculus

/-- **[ABBDeSS12b, Theorem 6], p. 13**: on `L^p(Γ)` (any normed space), with `H_Γ` and the weakly
singular part bounded, `H^K_Γ = H_Γ + (2/c)W` and `P^±_K` are bounded. -/
theorem theorem_6 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (H0 W : X →L[ℂ] X)
    (c : ℂ) :
    ∃ C : ℝ, ∀ g, ‖(H0 + (2 / c) • W) g‖ ≤ C * ‖g‖ ∧
      ‖c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • (H0 + (2 / c) • W) g)‖ ≤ C * ‖g‖ ∧
      ‖c • (-(1 / 2 : ℂ) • g + (1 / 2 : ℂ) • (H0 + (2 / c) • W) g)‖ ≤ C * ‖g‖ :=
  exists_norm_perturbedHilbert_le H0 W c

/-- **The hypotheses of the calculus are consistent with the paper's constant**: a model with
`c = (−1)^{n(n+1)/2}(2i)ⁿ`, in which the printed solution (12) of Theorem 8 fails. -/
theorem section_5_model (n : ℕ) :
    ¬ (RiemannCalculus.model (hermConst n) (one_le_norm_hermConst n)).IsRiemannSolution
        (algebraMap ℂ ℂ ((1 : ℂˣ) : ℂ)) 1
        (((1 : ℂˣ) : ℂ) • (RiemannCalculus.model (hermConst n) (one_le_norm_hermConst n)).Cp
          ((((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) • 1))
        ((RiemannCalculus.model (hermConst n) (one_le_norm_hermConst n)).Cm
          ((((1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) • 1)) :=
  RiemannCalculus.model_riemann_printed _ (hermConst_ne_one n)

/-! ## Errata -/

section Errata

variable {A B Vp Vm : Type*} [CommRing A] [Algebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [AddCommGroup Vp] [Module ℂ Vp] [Module A Vp]
  [AddCommGroup Vm] [Module ℂ Vm] [Module A Vm] (S : RiemannCalculus A B Vp Vm)

/-- **[ABBDeSS12b, Proposition 1], p. 11, as printed fails**: with `𝒦` injective (`k ≠ 0`,
`equation_6`), `C^K_Γ[G₁₂] + T^K_Ω[𝒟_{(Z,Z†)} G₁₂] = cG₁₂` in `Ω⁺` holds only for `G₁₂ = 0` (it is
`T^K_Ω[𝒟^𝒦 G₁₂]`, `proposition_1`, `proposition_1_calculus`). -/
theorem proposition_1_printed (hK : ∀ u, S.Kp u = 0 → u = 0) {u : Vp} (hu : u ∈ S.dom)
    (h : S.Cp (S.bvp u) + S.Tp (S.D0p u) = S.c • u) : u = 0 :=
  S.borelPompeiu_printed hK hu h

/-- **[ABBDeSS12b, proof of Proposition 5], p. 12, as printed fails**: for `k ≠ 0` no fundamental
solution `θ_k` of `Δ + k²` gives `𝓔_K − 𝓔 = [[(E_k − E) + i(E|_k − E|), −(E_k − E) + i(E|_k − E|)],
…]` (it is its negative, `section_4_kernel_difference`). -/
theorem proposition_5_proof_printed {n : ℕ} (hn : 0 < n) {k : ℝ} (hk : k ≠ 0)
    {θ : CliffordDist (n + n)} (hθ : helmholtzD n k θ = deltaD _)
    (h1 : helmKernelD n k θ - hermKernelD n = (helmE k θ - fundamentalSolutionD _) +
      Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n))
    (h2 : helmKernelStarD n k θ - hermKernelDaggerD n = -(helmE k θ - fundamentalSolutionD _) +
      Complex.I • (helmEJ n k θ - twistedFundamentalSolutionD n)) : False :=
  helmKernelD_sub_printed hn hk hθ h1 h2

/-- **[ABBDeSS12b, Theorem 8, (12)], p. 14, as printed fails**: with `c = (−1)^{n(n+1)/2}(2i)ⁿ`,
`Φ = X C^K_Γ[G⁻¹F]` solves (11) only for `F = 0` (it is `c⁻¹ X C^K_Γ[G⁻¹F]`, `theorem_8`). -/
theorem theorem_8_printed {n : ℕ} (hc : S.c = hermConst n) (G : Aˣ) (F : B)
    (h : S.IsRiemannSolution (algebraMap A B G) F ((G : A) • S.Cp (((G⁻¹ : Aˣ) : A) • F))
      (S.Cm (((G⁻¹ : Aˣ) : A) • F))) : F = 0 :=
  S.riemann_const_printed (hc ▸ hermConst_ne_one n) G F h

/-- **[ABBDeSS12b, §5], p. 15, as printed fails**: with `c = (−1)^{n(n+1)/2}(2i)ⁿ`, the jump
`φ = [Φ]⁺ − [Φ]⁻` of `Φ = C^K_Γ[φ]` holds only for `φ = 0` (it is `cφ`, `equation_15`). -/
theorem section_5_jump_printed {n : ℕ} (hc : S.c = hermConst n) {φ : B}
    (h : φ = S.bvp (S.Cp φ) - S.bvm (S.Cm φ)) : φ = 0 :=
  S.jump_printed (hc ▸ hermConst_ne_one n) h

/-- **[ABBDeSS12b, (15)], p. 15, as printed fails**: with `c = (−1)^{n(n+1)/2}(2i)ⁿ`, a solution of
(14) satisfies `φ = (G − 𝟏₀)P⁻_K[φ] + F` only for `φ = 0` (it is `cφ = …`, `equation_15`). -/
theorem equation_15_printed {n : ℕ} (hc : S.c = hermConst n) {G F φ : B}
    (h14 : S.pPlus φ = G * S.pMinus φ + F) (h15 : φ = (G - 1) * S.pMinus φ + F) : φ = 0 :=
  S.sie_printed (hc ▸ hermConst_ne_one n) h14 h15

end Errata

end CliffordAnalysis.ABBDeSS12b
