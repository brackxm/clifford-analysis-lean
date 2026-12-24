/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallMatrixHilbert

/-!
# [ABBDeSMS14]: Dirichlet type problems in Hermitian Clifford analysis

R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper, T. Moreno García and F. Sommen,
"Dirichlet type problems in Hermitian Clifford analysis," *J. Math. Anal. Appl.* **417**(1) (2014),
439–450, doi:10.1016/j.jmaa.2014.03.017 (bibliographic data from Crossref). Read on the authors'
preprint in the corpus (15 pp., dated 2013-12-30), whose page numbers the docstrings cite. §2
(pp. 2–4): h-monogenic and H-monogenic functions, Definitions 1–2, `𝒟_{(Z,Z†)}`, `𝓔`, the circulant
matrices, `4𝒟𝒟† = Δ`, the function spaces, the problems (2)–(5). §3 (pp. 5–9): the Hermitian Cauchy,
Teodorescu and Hilbert transforms, the Remark, Theorems 1–4, Corollary 1, `P^±_Γ` (§3.1),
Propositions 1–3, `ℙ`, `ℚ` (§3.2). §4 (pp. 10–13): Theorem 5, (6), the problems (7)–(10),
Theorem 6, Proposition 4, Theorem 7.

The setting: `ℝ^{2n}`, the paper's `n ≥ 1` written `n + 1` (dimension `n + 1 + n + 1`) for the
smooth function theory and `n` (dimension `n + n`) for distributions; a circulant matrix
`[[g₁, g₂], [g₂, g₁]]` is its first row `(g₁, g₂)`; `𝒟_{(Z,Z†)}` on matrix distributions is
`hermMatDiracD`, its conjugate `hermMatDiracDaggerD`, `Δ = diag(Δ₂ₙ, Δ₂ₙ)` is `hermMatLapD`, the swap
`[[g₁, g₂], [g₂, g₁]] ↦ [[g₂, g₁], [g₁, g₂]]` is `circSwapD`; on smooth functions the bounded smooth
domain `Ω = Ω⁺` with boundary `Γ` and exterior `Ω⁻` is `D : ClassicalAnalysis.SmoothDomain`
(`domainInner D`, `domainOuter D`), the Hermitian Cauchy integral is `matrixCauchy` ([BDKDeSPS09]),
`T_Ω` is `hermMatTeod`, `L²(Γ)` of the circulant matrices is `HermMatL2 D` with the matrix Hilbert
transform `𝐇` of [BDKDeS08] (`matrixHilbertData D`), `P^±_Γ` are `matPPlus`, `matPMinus`; the
constant `(−1)^{n(n+1)/2}(2i)ⁿ` is `hermConst n`.

Where the formal statement departs from the paper:

* **the Sobolev setting: discharged on the unit ball, a hypothesis on general domains**. The paper
  quotes the spaces `W₂ᵏ(Ω)` and `W₂^{k−½}(Γ)` of circulant matrix functions, the trace, the mapping
  properties of the Remark (§3) and the analytic Theorems 1–4 from Gürlebeck–Sprössig and
  Michlin–Prößdorf; they are the fields of a `ClassicalAnalysis.DirichletCalculus` (with the
  Dirichlet problem for the Laplacian, uniqueness in `W₂¹` and existence in `W̊₂¹ ∩ W₂^{k+1}`, and
  Stokes' formula against a function with vanishing trace), from which Propositions 1–4,
  Theorems 5–7 and the problems (7)–(10) are proved; `W k` is `W₂ᵏ(Ω)` and `Wb k` is `W₂^{k−½}(Γ)`;
  the identity `4𝒟² = σΔ` the fields assume is proved for the matrix Dirac operator on
  distributions (`section_2_dirac_sq`). **On the unit ball every field is a theorem**, for the
  circulant matrix distributions with the scales `W₂ᵏ(B)` and `W₂^{k−½}(∂B)`
  (`ballSobolevDirichletCalculus`: `T_B`, `C_{∂B}` extended by density from the polynomial core,
  the pairing `∫_B U†V` through the `L²(B)` coordinates, the Dirichlet problem for `Δ` in
  `W̊₂¹(B)`), so Theorems 5–7 hold there for Sobolev data (`theorem_5_ball_sobolev`,
  `theorem_6_ball_sobolev`, `theorem_7_ball_sobolev`), and on the polynomial core alone for
  polynomial data (`ballDirichletCalculus`, `theorem_5_ball`, `theorem_6_ball`, `theorem_7_ball`),
  `H_Γ` read through the Plemelj formula, `H = 2c⁻¹ tr C − I`, in both; on `W₂^{k+½}(∂B)` this `H` is
  the matrix Hilbert transform `𝐇` of [BDKDeS08] on `L²(∂B)` and `tr C`, `trExt` are the interior and
  exterior normal boundary values of Theorem 4 (`section_3_hilbert_ball_sobolev`,
  `theorem_4_inner_ball_sobolev`, `theorem_4_outer_ball_sobolev`, through `matToSph`), and in `B`
  the Cauchy integral of the calculus is that of §3 (i), almost everywhere in its `L²(B)`
  coordinates (`remark_iv_ball_sobolev`). On a general bounded smooth
  domain the Sobolev scales remain hypotheses. The analytic
  Theorems 1–4 and Corollary 1 are stated for the library's smooth function theory: `C¹` functions
  near `closure Ω⁺` ([BDKDeSPS09]), Theorem 3 for `C¹` integrable functions on an open set, and
  Theorem 4 on `L²(Γ)` with the boundary values of [BDKDeS08];
* `Ω⁻` in Theorem 3 is any open set disjoint from `Ω` (`domainOuter D` among them);
* `im ℚ` in Proposition 3 is `𝒟(W̊₂¹(Ω) ∩ W₂¹(Ω))`, the `k = 0` summand of Proposition 2; "the
  isomorphism" of Proposition 4 is a linear bijection (`Set.BijOn`), and `(tr_Γ T_Ω C_Γ)⁻¹` its
  inverse (`trTCInv`);
* the unique solution of Theorem 5 is stated in `W₂ᵏ(Ω)`, the printed "`Ξ ∈ W₂^{k+1}(Ω)`" read
  through `theorem_5_regularity`: it holds iff `G ∈ W₂^{k+½}(Γ)`;
* the H-monogenic matrix functions are a right module over `CM²ˣ²` and are harmonic: stated for
  matrix distributions;
* not stated: §1, the recalled §2 basics proved where they first appeared ([BDKDeS08],
  [BDKDeSPS09], [BDeSLES09]: `𝒟𝓔 = δ` is restated), the trace operator and the Slobodetzkij spaces
  as objects (the paper recalls them from Wloka), the Remark's mapping properties (hypotheses; (iv)
  is stated on the unit ball, `remark_iv_ball_sobolev`), and the remark that `ℙ` generalizes the Bergman projection.

The section *Errata* states the printed forms the library refutes: `P⁺_Γ + P⁻_Γ =
I` and `[P^±_Γ]² = P^±_Γ` (p. 7; with Theorem 4 they are `(−1)^{n(n+1)/2}(2i)ⁿ I` and
`(−1)^{n(n+1)/2}(2i)ⁿ P^±_Γ`), the representation `Ξ = C_Γ G + T_Ω F` of Theorem 5 (p. 10; it is
`c⁻¹(C_Γ G + T_Ω F)`, `c = (−1)^{n(n+1)/2}(2i)ⁿ`), the solution `T_Ω ℚ T_Ω F` of (7)–(8) (p. 11;
`c⁻² T_Ω ℚ T_Ω F`, the proof using `𝒟 T_Ω = I` against Theorem 3) and the representation of
Theorem 6 (p. 12; `c⁻¹(C_Γ G + T_Ω ℙ 𝒟 H) + c⁻² T_Ω ℚ T_Ω F`).

This file is [ABBDeSMS14]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set ClassicalAnalysis

open Classical

open scoped TensorProduct

namespace CliffordAnalysis.ABBDeSMS14

/-! ## §2: H-monogenic functions ([ABBDeSMS14, §2], pp. 2–4) -/

section Smooth

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-- **[ABBDeSMS14, Definition 1], p. 2**: `g` is h-monogenic, `∂_Z g = 0 = ∂_{Z†} g`, iff
`∂_X g = 0 = ∂_{X|} g`. -/
theorem definition_1 (g : 𝔼 → 𝔸) (x : 𝔼) :
    (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) ↔ (cDirac g x = 0 ∧ cDiracJ g x = 0) :=
  (cDirac_eq_zero_and_iff g x).symm

/-- **[ABBDeSMS14, Definition 2], p. 3**: `G₁₂ = [[g₁, g₂], [g₂, g₁]]` is (left) H-monogenic iff
`𝒟_{(Z,Z†)} G₁₂ = O`, i.e. `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`. -/
theorem definition_2 (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g₁ g₂ x ↔
      hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0 :=
  Iff.rfl

/-- **[ABBDeSMS14, §2], p. 4**: `G₀ = diag(g)` is H-monogenic iff `g` is h-monogenic. -/
theorem section_2_G0 (g : 𝔼 → 𝔸) (x : 𝔼) :
    IsHMonogenicAt g 0 x ↔ (hDiracZ g x = 0 ∧ hDiracZDagger g x = 0) := by
  simp [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero]

end Smooth

/-- **[ABBDeSMS14, §2], p. 3**: the circulant matrices `CM²ˣ²` over `ℂ_{2n}`: `A + B` and `AB` are
circulant, the product is associative, and the componentwise conjugate satisfies `(A†)† = A`,
`(Aa)† = a†A†`, `(A + B)† = A† + B†`, `(AB)† = B†A†`. -/
theorem section_2_circulant {m : ℕ} (a b c : (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) ×
      (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) (r : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    circMatrix a + circMatrix b = circMatrix (a + b) ∧
      circMatrix a * circMatrix b = circMatrix (circMul a b) ∧
      circMul (circMul a b) c = circMul a (circMul b c) ∧
      circConj (complexCliffordConj m) (circConj (complexCliffordConj m) a) = a ∧
      circConj (complexCliffordConj m) (a.1 * r, a.2 * r) =
        (complexCliffordConj m r * complexCliffordConj m a.1,
          complexCliffordConj m r * complexCliffordConj m a.2) ∧
      circConj (complexCliffordConj m) (a + b) =
        circConj (complexCliffordConj m) a + circConj (complexCliffordConj m) b ∧
      circConj (complexCliffordConj m) (circMul a b) =
        circMul (circConj (complexCliffordConj m) b) (circConj (complexCliffordConj m) a) :=
  ⟨circMatrix_add a b, circMatrix_mul a b, circMul_assoc a b c, circConj_circConj
    complexCliffordConj_complexCliffordConj a, circConj_mul_right complexCliffordConj_mul a r,
    circConj_add (map_add _) a b, circConj_circMul (map_add _) complexCliffordConj_mul a b⟩

section Distributions

variable {n : ℕ}

local notation "𝒟'" => CliffordDist (n + n)

/-- **[ABBDeSMS14, (1)], p. 3**: `𝒟_{(Z,Z†)} = [[∂_Z, ∂_{Z†}], [∂_{Z†}, ∂_Z]]` on first rows, and
its conjugate `(𝒟_{(Z,Z†)})† = [[∂_{Z†}, ∂_Z], [∂_Z, ∂_{Z†}]]` is `𝒟_{(Z,Z†)}` on the swapped matrix. -/
theorem equation_1 (T : 𝒟' × 𝒟') :
    hermMatDiracD n T = (hDiracZD n T.1 + hDiracZDaggerD n T.2, hDiracZDaggerD n T.1 + hDiracZD n T.2) ∧
      hermMatDiracDaggerD n T = hermMatDiracD n (circSwapD n T) ∧
      hermMatDiracDaggerD n T = circSwapD n (hermMatDiracD n T) :=
  ⟨rfl, (hermMatDiracDaggerD_eq T).1, (hermMatDiracDaggerD_eq T).2⟩

/-- **[ABBDeSMS14, §2], p. 3**: `𝒟_{(Z,Z†)} 𝓔 = δ = diag(δ)` for `𝓔 = [[𝓔, 𝓔†], [𝓔†, 𝓔]]`,
`𝓔 = −(E + iE|)`, `𝓔† = E − iE|`. -/
theorem section_2_fundamental (hn : 0 < n) :
    hermMatDiracD n (hermKernelD n, hermKernelDaggerD n) = (deltaD _, 0) :=
  hermMatDiracD_hermKernelD hn

/-- **[ABBDeSMS14, §2], p. 3**: `4𝒟_{(Z,Z†)}(𝒟_{(Z,Z†)})† = 4(𝒟_{(Z,Z†)})†𝒟_{(Z,Z†)} = Δ`. -/
theorem section_2_laplacian (T : 𝒟' × 𝒟') :
    (4 : ℂ) • hermMatDiracD n (hermMatDiracDaggerD n T) = hermMatLapD n T ∧
      (4 : ℂ) • hermMatDiracDaggerD n (hermMatDiracD n T) = hermMatLapD n T :=
  four_hermMatDiracD_dagger T

/-- **[ABBDeSMS14, proof of Theorem 6], p. 12**: `4𝒟²_{(Z,Z†)} = σΔ`, so that `𝒟²Ξ = O` implies
`ΔΞ = O`; this is the identity `DirichletCalculus.four_D_D`. -/
theorem section_2_dirac_sq (T : 𝒟' × 𝒟') :
    (4 : ℂ) • hermMatDiracD n (hermMatDiracD n T) = circSwapD n (hermMatLapD n T) :=
  four_hermMatDiracD_sq T

/-- **[ABBDeSMS14, §2], p. 3**: `H_l` is a right module over `CM²ˣ²`: `𝒟(GA) = (𝒟G)A`. -/
theorem section_2_right_module (a : ComplexClifford (n + n) × ComplexClifford (n + n))
    (T : 𝒟' × 𝒟') : hermMatDiracD n (circRmulD a T) = circRmulD a (hermMatDiracD n T) :=
  hermMatDiracD_circRmulD a T

/-- **[ABBDeSMS14, §2], p. 4**: an H-monogenic matrix function is harmonic, `Δ[G₁₂] = O`. -/
theorem section_2_harmonic {T : 𝒟' × 𝒟'} (h : hermMatDiracD n T = 0) : hermMatLapD n T = 0 :=
  hermMatLapD_eq_zero h

end Distributions

/-! ## §3: the Hermitian Clifford operator calculus ([ABBDeSMS14, §3], pp. 5–9) -/

section Calculus

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)

/-- **[ABBDeSMS14, §3 (ii)], p. 5**: the Hermitian Teodorescu transform
`T_Ω G₁₂(Y) = −∫_Ω 𝓔(Z − V) G₁₂(X) dW(Z, Z†)`, on first rows. -/
theorem section_3_teodorescu {D : SmoothDomain (n + 1 + n + 1)} {U : Set 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : CCont U g₁) (hg₂ : CCont U g₂)
    (Y : 𝔼) :
    (hermMatTeod (domainInner D) g₁ g₂).1 Y =
        -hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (g₁ x, g₂ x)).1) ∧
      (hermMatTeod (domainInner D) g₁ g₂).2 Y =
        -hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (g₁ x, g₂ x)).2) :=
  hermMatTeod_eq_integral hsub hg₁ hg₂ Y

/-- **[ABBDeSMS14, Theorem 1], p. 6 (Stokes)**:
`∫_Γ F₁₂ N G₁₂ dH^{2n−1} = ∫_Ω [(F₁₂ 𝒟) G₁₂ + F₁₂ (𝒟 G₁₂)] dW(Z, Z†)`, on first rows, for `C¹`
functions near `closure Ω`. -/
theorem theorem_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f₁ f₂ g₁ g₂ : 𝔼 → 𝔸}
    (hf₁ : PartsContDiffOn f₁ U) (hf₂ : PartsContDiffOn f₂ U) (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    (hIntegral D (fun ζ => (circMul (circMul (f₁ (𝔢 ζ), f₂ (𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).1),
      hIntegral D (fun ζ => (circMul (circMul (f₁ (𝔢 ζ), f₂ (𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).2)) =
    (hVolW D (fun x => (circMul (hRightDiracZ f₁ x + hRightDiracZDagger f₂ x,
        hRightDiracZDagger f₁ x + hRightDiracZ f₂ x) (g₁ x, g₂ x) +
          circMul (f₁ x, f₂ x) (hDiracZ g₁ x + hDiracZDagger g₂ x,
            hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
      hVolW D (fun x => (circMul (hRightDiracZ f₁ x + hRightDiracZDagger f₂ x,
        hRightDiracZDagger f₁ x + hRightDiracZ f₂ x) (g₁ x, g₂ x) +
          circMul (f₁ x, f₂ x) (hDiracZ g₁ x + hDiracZDagger g₂ x,
            hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) :=
  matrixStokes hU hsub hf₁ hf₂ hg₁ hg₂

/-- **[ABBDeSMS14, Theorem 2], p. 6 (Borel–Pompeiu), `Y ∈ Ω⁺`**:
`C_Γ G₁₂(Y) + T_Ω 𝒟 G₁₂(Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, with
`T_Ω 𝒟G₁₂ = −∫_Ω 𝓔(Z − V)[𝒟G₁₂] dW` (`section_3_teodorescu`). -/
theorem theorem_2_inner (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) :=
  hermCauchyPompeiu_inner hY hU hsub hg₁ hg₂

/-- **[ABBDeSMS14, Theorem 2], p. 6, `Y ∈ Ω⁻`**: `C_Γ G₁₂(Y) + T_Ω 𝒟 G₁₂(Y) = O`. -/
theorem theorem_2_outer (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainOuter D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 :=
  hermCauchyPompeiu_outer hY hU hsub hg₁ hg₂

/-- **[ABBDeSMS14, Corollary 1], p. 6**: for `G₁₂` H-monogenic,
`C_Γ G₁₂(Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` in `Ω⁺`, `O` in `Ω⁻`. -/
theorem corollary_1 (D : SmoothDomain (n + 1 + n + 1)) {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hmon : ∀ x ∈ domainInner D, IsHMonogenicAt g₁ g₂ x) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then (hermConst n • g₁ Y, hermConst n • g₂ Y) else 0 :=
  matrixCauchy_eq_of_isHMonogenicAt hY hU hsub hg₁ hg₂ hmon

/-- **[ABBDeSMS14, Theorem 3], p. 6, `Y ∈ Ω⁺`**:
`𝒟_{(Z,Z†)} T_Ω G₁₂(Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`. -/
theorem theorem_3_inner {Ω : Set 𝔼} (hΩ : IsOpen Ω) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ Ω) (hg₂ : PartsContDiffOn g₂ Ω) (hi₁ : PartsIntegrableOn g₁ Ω)
    (hi₂ : PartsIntegrableOn g₂ Ω) {Y : 𝔼} (hY : Y ∈ Ω) :
    (hDiracZ (hermMatTeod Ω g₁ g₂).1 Y + hDiracZDagger (hermMatTeod Ω g₁ g₂).2 Y,
        hDiracZDagger (hermMatTeod Ω g₁ g₂).1 Y + hDiracZ (hermMatTeod Ω g₁ g₂).2 Y) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) :=
  hermMatTeod_spec hΩ hg₁ hg₂ hi₁ hi₂ hY

/-- **[ABBDeSMS14, Theorem 3], p. 6, `Y ∈ Ω⁻`**: `𝒟_{(Z,Z†)} T_Ω G₁₂(Y) = O`. -/
theorem theorem_3_outer {Ω Ω₀ : Set 𝔼} (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀) (hd : Disjoint Ω Ω₀)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω) (hg₂ : PartsContDiffOn g₂ Ω)
    (hi₁ : PartsIntegrableOn g₁ Ω) (hi₂ : PartsIntegrableOn g₂ Ω) {Y : 𝔼} (hY : Y ∈ Ω₀) :
    (hDiracZ (hermMatTeod Ω g₁ g₂).1 Y + hDiracZDagger (hermMatTeod Ω g₁ g₂).2 Y,
        hDiracZDagger (hermMatTeod Ω g₁ g₂).1 Y + hDiracZ (hermMatTeod Ω g₁ g₂).2 Y) = 0 :=
  hermMatTeod_spec_outer hΩ hΩ₀ hd hg₁ hg₂ hi₁ hi₂ hY

/-- **[ABBDeSMS14, Theorem 4], p. 6 (Plemelj–Sokhotski), the interior trace**:
`tr_Γ C_Γ[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ(½I + ½𝐇)[G₁₂] = P⁺_Γ[G₁₂]`. -/
theorem theorem_4_inner (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).1) (pairOf (matPPlus D G)).1 ∧
      HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 D G Y).2) (pairOf (matPPlus D G)).2 := by
  rw [(matPPlus_boundaryValue G).1, (matPPlus_boundaryValue G).2]
  exact hasInnerBoundaryValue_matrixCauchyL2 G

/-- **[ABBDeSMS14, Theorem 4], p. 6 (Plemelj–Sokhotski), the exterior trace**:
`tr⁻_Γ C_Γ[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ(−½I + ½𝐇)[G₁₂] = −P⁻_Γ[G₁₂]`. -/
theorem theorem_4_outer (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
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

/-- **[ABBDeSMS14, §3.1], p. 7**: `P⁺_Γ + P⁻_Γ = (−1)^{n(n+1)/2}(2i)ⁿ I`, `P⁺_Γ P⁻_Γ = P⁻_Γ P⁺_Γ = 0`,
`[P^±_Γ]² = (−1)^{n(n+1)/2}(2i)ⁿ P^±_Γ`: `(−1)^{n(n+1)/2}(2i)ⁿ` times complementary projections. -/
theorem section_3_1_projections (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    matPPlus D G + matPMinus D G = msmul (hermConst n) G ∧
      (matPPlus D (matPMinus D G) = 0 ∧ matPMinus D (matPPlus D G) = 0) ∧
      matPPlus D (matPPlus D G) = msmul (hermConst n) (matPPlus D G) ∧
      matPMinus D (matPMinus D G) = msmul (hermConst n) (matPMinus D G) :=
  ⟨matPPlus_add_matPMinus G, matPPlus_matPMinus G, matPPlus_matPPlus G⟩

/-- **[ABBDeSMS14, §3.1], p. 7**: `P⁺_Γ` maps onto the boundary values of the matrix functions
H-monogenic in `Ω⁺` (the matrix Hardy space, [BDKDeS08, Theorem 5.1 P(4)]), `P⁻_Γ` onto
`ker(𝐇 + I)`. -/
theorem section_3_1_images (D : SmoothDomain (n + 1 + n + 1)) (G : HermMatL2 D) :
    (matPPlus D G ∈ (matrixHilbertData D).hardyPlus ∧
      (G ∈ (matrixHilbertData D).hardyPlus → matPPlus D G = msmul (hermConst n) G)) ∧
    (matPMinus D G ∈ (matrixHilbertData D).hardyMinus ∧
      (G ∈ (matrixHilbertData D).hardyMinus → matPMinus D G = msmul (hermConst n) G)) :=
  ⟨matPPlus_mem_hardy G, matPMinus_mem_hardyMinus G⟩

end Calculus

/-! ## §§3.2–4: the orthogonal decomposition and the Dirichlet problems -/

section Abstract

variable {V B M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup M] (S : DirichletCalculus V B M)

/-- **[ABBDeSMS14, Proposition 1], p. 7**:
`(W₂ᵏ(Ω) ∩ ker 𝒟) ∩ 𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω)) = {0}`. -/
theorem proposition_1 (k : ℕ) : S.kerW k ⊓ S.diracImage k = ⊥ :=
  S.inf_ker_eq_bot k

/-- **[ABBDeSMS14, Proposition 2], p. 7**: `W₂ᵏ(Ω) = (W₂ᵏ(Ω) ∩ ker 𝒟) ⊕ 𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω))`,
orthogonal for `⟨U, V⟩ = ∫_Ω U† V dW`: the sum, the orthogonality, and the second summand is the
orthogonal complement of the first in `W₂ᵏ(Ω)`. -/
theorem proposition_2 (k : ℕ) :
    S.kerW k ⊔ S.diracImage k = S.W k ∧
      (∀ a ∈ S.kerW k, ∀ b ∈ S.diracImage k, S.ip a b = 0) ∧
      ∀ u, u ∈ S.diracImage k ↔ u ∈ S.W k ∧ ∀ a ∈ S.kerW k, S.ip a u = 0 :=
  ⟨S.ker_sup_eq k, fun _ ha _ hb => S.ip_ker_dirac_eq_zero ha hb, fun _ => S.mem_diracImage_iff⟩

/-- **[ABBDeSMS14, §3.2], p. 9**: the projections `ℙ`, `ℚ` of the decomposition keep `W₂ᵏ(Ω)`:
`ℙ u ∈ W₂ᵏ(Ω) ∩ ker 𝒟`, `ℚ u ∈ 𝒟(W̊₂¹(Ω) ∩ W₂^{k+1}(Ω))`, `ℙ + ℚ = I`. -/
theorem section_3_2_projections {k : ℕ} {u : V} (hu : u ∈ S.W k) :
    S.bergman u ∈ S.kerW k ∧ S.bergmanCompl u ∈ S.diracImage k ∧
      S.bergman u + S.bergmanCompl u = u :=
  ⟨(S.bergman_mem hu).1, (S.bergman_mem hu).2, S.bergman_add_compl u⟩

/-- **[ABBDeSMS14, Proposition 3], p. 9**: for `F ∈ L₂(Ω)`, `tr T_Ω F = 0` iff `F ∈ im ℚ`. -/
theorem proposition_3 {F : V} (hF : F ∈ S.W 0) : S.tr (S.T F) = 0 ↔ F ∈ S.diracImage 0 :=
  S.tr_T_eq_zero_iff hF

/-- **[ABBDeSMS14, Theorem 5], p. 10**: for `F ∈ W₂ᵏ(Ω)`, `G ∈ W₂^{k−½}(Γ)`, `k ≥ 1`, the problem
(2)–(3) `𝒟Ξ = F` in `Ω`, `Ξ = G` on `Γ` has a solution iff `P⁻_Γ[G] = tr_Γ T_Ω[F]` (6). -/
theorem theorem_5 {k : ℕ} {F : V} {G : B} (hF : F ∈ S.W (k + 1)) (hG : G ∈ S.Wb (k + 1)) :
    (∃ Ξ ∈ S.W 1, S.D Ξ = F ∧ S.tr Ξ = G) ↔ S.pMinus G = S.tr (S.T F) :=
  S.exists_solution_iff hF hG

/-- **[ABBDeSMS14, Theorem 5], p. 10, the solution**: it is unique, it is
`Ξ = c⁻¹(C_Γ G + T_Ω F)`, and it lies in `W₂ᵏ(Ω)`. -/
theorem theorem_5_solution {k : ℕ} {Ξ Ξ' F : V} {G : B} (hΞ : Ξ ∈ S.W 1) (hD : S.D Ξ = F)
    (ht : S.tr Ξ = G) (hΞ' : Ξ' ∈ S.W 1) (hD' : S.D Ξ' = F) (ht' : S.tr Ξ' = G)
    (hF : F ∈ S.W (k + 1)) (hG : G ∈ S.Wb (k + 1)) :
    Ξ = Ξ' ∧ Ξ = S.c⁻¹ • (S.C G + S.T F) ∧ Ξ ∈ S.W (k + 1) :=
  ⟨S.solution_unique hΞ hΞ' hD hD' ht ht', S.solution_eq hΞ hD ht, S.solution_mem hΞ hD ht hF hG⟩

/-- **[ABBDeSMS14, Theorem 5], p. 10, the regularity**: the solution lies in `W₂^{k+1}(Ω)` iff
`G ∈ W₂^{k+½}(Γ)`. -/
theorem theorem_5_regularity {k : ℕ} {Ξ F : V} {G : B} (hΞ : Ξ ∈ S.W 1) (hD : S.D Ξ = F)
    (ht : S.tr Ξ = G) (hF : F ∈ S.W (k + 1)) : Ξ ∈ S.W (k + 2) ↔ G ∈ S.Wb (k + 2) :=
  S.solution_mem_succ_iff hΞ hD ht hF

/-- **[ABBDeSMS14, (7)–(8)], pp. 10–11**: for `F ∈ W₂ᵏ(Ω)`, `Ξ = c⁻² T_Ω ℚ T_Ω[F] ∈ W₂^{k+2}(Ω)`
solves `𝒟²Ξ = F` in `Ω`, `Ξ = 0` on `Γ`. -/
theorem equation_7_8 {k : ℕ} {F : V} (hF : F ∈ S.W k) :
    (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)) ∈ S.W (k + 2) ∧
      S.tr ((S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F))) = 0 ∧
      S.D (S.D ((S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)))) = F :=
  S.dirichlet2_zero hF

/-- **[ABBDeSMS14, (9)–(10)], p. 11**: for `G ∈ W₂^{k+3/2}(Γ)` with a `W₂^{k+2}(Ω)`-extension
`H`, `Ξ = c⁻¹(C_Γ[G] + T_Ω ℙ 𝒟 H) ∈ W₂^{k+2}(Ω)` solves `𝒟²Ξ = 0` in `Ω`, `Ξ = G` on `Γ`. -/
theorem equation_9_10 {k : ℕ} {G : B} {H : V} (hH : H ∈ S.W (k + 2)) (htr : S.tr H = G) :
    S.c⁻¹ • (S.C G + S.T (S.bergman (S.D H))) ∈ S.W (k + 2) ∧
      S.tr (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D H)))) = G ∧
      S.D (S.D (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D H))))) = 0 :=
  S.dirichlet2_boundary hH htr

/-- **[ABBDeSMS14, Theorem 6], p. 12**: for `F ∈ W₂ᵏ(Ω)`, `G ∈ W₂^{k+3/2}(Γ)`, `k ≥ 0`, and a
`W₂^{k+2}(Ω)`-extension `H` of `G`, the problem (4)–(5) has the solution
`Ξ = c⁻¹(C_Γ[G] + T_Ω ℙ[𝒟H]) + c⁻² T_Ω ℚ T_Ω[F] ∈ W₂^{k+2}(Ω)`, and it is unique. -/
theorem theorem_6 {k : ℕ} {F : V} {G : B} {H : V} (hF : F ∈ S.W k) (hH : H ∈ S.W (k + 2))
    (htr : S.tr H = G) :
    (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D H))) + (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)) ∈
        S.W (k + 2) ∧
      S.tr (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D H))) +
        (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F))) = G ∧
      S.D (S.D (S.c⁻¹ • (S.C G + S.T (S.bergman (S.D H))) +
        (S.c⁻¹) ^ 2 • S.T (S.bergmanCompl (S.T F)))) = F) ∧
    ∀ Ξ ∈ S.W 1, ∀ Ξ' ∈ S.W 1, S.D (S.D Ξ) = F → S.D (S.D Ξ') = F → S.tr Ξ = G →
      S.tr Ξ' = G → Ξ = Ξ' :=
  ⟨S.dirichlet2_solution hF hH htr, fun _ h₁ _ h₂ hD₁ hD₂ ht₁ ht₂ =>
    S.dirichlet2_unique h₁ h₂ hD₁ hD₂ ht₁ ht₂⟩

/-- **[ABBDeSMS14, Proposition 4], p. 12**: `tr_Γ T_Ω C_Γ` maps `W₂^{k+½}(Γ) ∩ im P⁺_Γ` bijectively
onto `W₂^{k+3/2}(Γ) ∩ im P⁻_Γ`. -/
theorem proposition_4 (k : ℕ) : Set.BijOn S.trTC (S.plusSpace k) (S.minusSpace k) :=
  S.bijOn_trTC k

/-- **[ABBDeSMS14, Theorem 7], p. 13**: for `Ξ ∈ W₂ᵏ(Ω)`, `k ≥ 1`,
`ℙ[Ξ] = C_Γ(tr_Γ T_Ω C_Γ)⁻¹ tr_Γ T_Ω[Ξ] ∈ W₂ᵏ(Ω)` and
`ℚ[Ξ] = (I − C_Γ(tr_Γ T_Ω C_Γ)⁻¹ tr_Γ T_Ω)[Ξ]`. -/
theorem theorem_7 {k : ℕ} {Ξ : V} (hΞ : Ξ ∈ S.W (k + 1)) :
    S.bergman Ξ = S.C (S.trTCInv k (S.tr (S.T Ξ))) ∧
      S.bergmanCompl Ξ = Ξ - S.C (S.trTCInv k (S.tr (S.T Ξ))) ∧
      S.C (S.trTCInv k (S.tr (S.T Ξ))) ∈ S.W (k + 1) :=
  S.bergman_eq hΞ

/-- **[ABBDeSMS14, §3.1], p. 7**: in the calculus, `P⁺_Γ = tr_Γ C_Γ` and `P⁻_Γ = −tr⁻_Γ C_Γ` satisfy
`P⁺ + P⁻ = c`, `P^±P^∓ = 0`, `(P^±)² = cP^±` and `im P^± = ker P^∓`. -/
theorem section_3_1_calculus (g : B) :
    S.pPlus g + S.pMinus g = S.c • g ∧ S.pPlus (S.pMinus g) = 0 ∧ S.pMinus (S.pPlus g) = 0 ∧
      S.pPlus (S.pPlus g) = S.c • S.pPlus g ∧ S.pMinus (S.pMinus g) = S.c • S.pMinus g ∧
      (g ∈ LinearMap.range S.pPlus ↔ S.pMinus g = 0) ∧
      (g ∈ LinearMap.range S.pMinus ↔ S.pPlus g = 0) :=
  ⟨S.pPlus_add_pMinus g, S.pPlus_pMinus g, S.pMinus_pPlus g, S.pPlus_pPlus g, S.pMinus_pMinus g,
    S.mem_range_pPlus, S.mem_range_pMinus⟩

/-- **The hypotheses of the calculus are consistent with the paper's constant**: a model with
`c = (−1)^{n(n+1)/2}(2i)ⁿ`, in which the problem `𝒟Ξ = 1`, `tr Ξ = 0` has the solution `Ξ = 1`
and the printed representation `C_Γ G + T_Ω F` is not it. -/
theorem section_4_model (n : ℕ) :
    ((1 : ℂ) ∈ (DirichletCalculus.model (hermConst n) hermConst_ne_zero).W 1 ∧
      (DirichletCalculus.model (hermConst n) hermConst_ne_zero).D 1 = 1 ∧
      (DirichletCalculus.model (hermConst n) hermConst_ne_zero).tr 1 = 0) ∧
    (1 : ℂ) ≠ (DirichletCalculus.model (hermConst n) hermConst_ne_zero).C 0 +
      (DirichletCalculus.model (hermConst n) hermConst_ne_zero).T 1 :=
  DirichletCalculus.model_solution_ne_printed _ (hermConst_ne_one n)

end Abstract

/-! ## Theorems 5–7 on the unit ball -/

section Ball

variable {n : ℕ}

/-- **[ABBDeSMS14, Theorem 5], p. 10, on the unit ball `B` of `ℝ^{2n}`**, for circulant matrix
functions with polynomial entries: `𝒟Ξ = F` in `B`, `Ξ = G` on `∂B` is solvable iff
`P⁻_{∂B}[G] = c G − tr C_{∂B}[G] = tr T_B[F]`, and the solution is `c⁻¹(C_{∂B}G + T_B F)`. -/
theorem theorem_5_ball (F : BallV n) (G : BallB n) :
    ((∃ Ξ, ballD Ξ = F ∧ ballTr Ξ = G) ↔ hermConst n • G - ballTr (ballC G) = ballTr (ballT F)) ∧
      ∀ Ξ, ballD Ξ = F → ballTr Ξ = G → Ξ = (hermConst n)⁻¹ • (ballC G + ballT F) :=
  ball_theorem_5 F G

/-- **[ABBDeSMS14, Theorem 6], p. 12, on the unit ball**: for `F` and an extension `H` of
`G = tr H`, `Ξ = c⁻¹(C_{∂B}[G] + T_B ℙ[𝒟H]) + c⁻² T_B ℚ T_B[F]` solves `𝒟²Ξ = F` in `B`, `Ξ = G` on
`∂B`, and the solution is unique. -/
theorem theorem_6_ball (F H : BallV n) :
    ballD (ballD ((hermConst n)⁻¹ • (ballC (ballTr H) +
        ballT ((ballDirichletCalculus n).bergman (ballD H))) +
        ((hermConst n)⁻¹) ^ 2 • ballT ((ballDirichletCalculus n).bergmanCompl (ballT F)))) = F ∧
      ballTr ((hermConst n)⁻¹ • (ballC (ballTr H) +
        ballT ((ballDirichletCalculus n).bergman (ballD H))) +
        ((hermConst n)⁻¹) ^ 2 • ballT ((ballDirichletCalculus n).bergmanCompl (ballT F))) =
          ballTr H ∧
      ∀ Ξ Ξ', ballD (ballD Ξ) = F → ballD (ballD Ξ') = F → ballTr Ξ = ballTr H →
        ballTr Ξ' = ballTr H → Ξ = Ξ' :=
  ball_theorem_6 F H

/-- **[ABBDeSMS14, Theorem 7], p. 13, on the unit ball**:
`ℙ[Ξ] = C_{∂B}(tr T_B C_{∂B})⁻¹ tr T_B[Ξ]` and `ℚ[Ξ] = Ξ − C_{∂B}(tr T_B C_{∂B})⁻¹ tr T_B[Ξ]`. -/
theorem theorem_7_ball (Ξ : BallV n) :
    (ballDirichletCalculus n).bergman Ξ =
        ballC ((ballDirichletCalculus n).trTCInv 0 (ballTr (ballT Ξ))) ∧
      (ballDirichletCalculus n).bergmanCompl Ξ =
        Ξ - ballC ((ballDirichletCalculus n).trTCInv 0 (ballTr (ballT Ξ))) :=
  ball_theorem_7 Ξ

/-- **[ABBDeSMS14, Theorem 5], p. 10, on the unit ball `B` of `ℝ^{2n}` for Sobolev data**: for
`F ∈ W₂^{k+1}(B)` and `G ∈ W₂^{k+½}(∂B)` of circulant matrix distributions, `𝒟Ξ = F` in `B`,
`Ξ = G` on `∂B` has a solution in `W₂¹(B)` iff `P⁻_{∂B}[G] = tr T_B[F]`, and every solution is
`c⁻¹(C_{∂B}G + T_B F)` and lies in `W₂^{k+1}(B)`. -/
theorem theorem_5_ball_sobolev {k : ℕ} {F : BallMatDist n} {G : SphereMatDist n}
    (hF : F ∈ ballMatSobolev n (k + 1)) (hG : G ∈ sphereMatSobolev n (k + 1)) :
    ((∃ Ξ ∈ ballMatSobolev n 1, ballMatD n Ξ = F ∧ ballMatTr n Ξ = G) ↔
        (ballSobolevDirichletCalculus n).pMinus G = ballMatTr n (ballTV n F)) ∧
      ∀ Ξ ∈ ballMatSobolev n 1, ballMatD n Ξ = F → ballMatTr n Ξ = G →
        Ξ = (hermConst n)⁻¹ • (ballCV n G + ballTV n F) ∧ Ξ ∈ ballMatSobolev n (k + 1) :=
  ⟨theorem_5 (ballSobolevDirichletCalculus n) hF hG, fun _ hΞ hD ht =>
    ⟨(ballSobolevDirichletCalculus n).solution_eq hΞ hD ht,
      (ballSobolevDirichletCalculus n).solution_mem hΞ hD ht hF hG⟩⟩

/-- **[ABBDeSMS14, Theorem 6], p. 12, on the unit ball for Sobolev data**: for `F ∈ W₂ᵏ(B)` and
`H ∈ W₂^{k+2}(B)` with trace `G`, `Ξ = c⁻¹(C_{∂B}[G] + T_B ℙ[𝒟H]) + c⁻² T_B ℚ T_B[F] ∈ W₂^{k+2}(B)`
solves `𝒟²Ξ = F` in `B`, `Ξ = G` on `∂B`, and the solution is unique in `W₂¹(B)`. -/
theorem theorem_6_ball_sobolev {k : ℕ} {F H : BallMatDist n} (hF : F ∈ ballMatSobolev n k)
    (hH : H ∈ ballMatSobolev n (k + 2)) :
    ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) +
          ballTV n ((ballSobolevDirichletCalculus n).bergman (ballMatD n H))) +
        ((hermConst n)⁻¹) ^ 2 • ballTV n ((ballSobolevDirichletCalculus n).bergmanCompl
          (ballTV n F)) ∈ ballMatSobolev n (k + 2) ∧
      ballMatTr n ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) +
          ballTV n ((ballSobolevDirichletCalculus n).bergman (ballMatD n H))) +
        ((hermConst n)⁻¹) ^ 2 • ballTV n ((ballSobolevDirichletCalculus n).bergmanCompl
          (ballTV n F))) = ballMatTr n H ∧
      ballMatD n (ballMatD n ((hermConst n)⁻¹ • (ballCV n (ballMatTr n H) +
          ballTV n ((ballSobolevDirichletCalculus n).bergman (ballMatD n H))) +
        ((hermConst n)⁻¹) ^ 2 • ballTV n ((ballSobolevDirichletCalculus n).bergmanCompl
          (ballTV n F)))) = F) ∧
    ∀ Ξ ∈ ballMatSobolev n 1, ∀ Ξ' ∈ ballMatSobolev n 1, ballMatD n (ballMatD n Ξ) = F →
      ballMatD n (ballMatD n Ξ') = F → ballMatTr n Ξ = ballMatTr n H →
        ballMatTr n Ξ' = ballMatTr n H → Ξ = Ξ' :=
  theorem_6 (ballSobolevDirichletCalculus n) hF hH rfl

/-- **[ABBDeSMS14, Theorem 7], p. 13, on the unit ball for Sobolev data**: for `Ξ ∈ W₂^{k+1}(B)`,
`ℙ[Ξ] = C_{∂B}(tr T_B C_{∂B})⁻¹ tr T_B[Ξ] ∈ W₂^{k+1}(B)` and
`ℚ[Ξ] = Ξ − C_{∂B}(tr T_B C_{∂B})⁻¹ tr T_B[Ξ]`. -/
theorem theorem_7_ball_sobolev {k : ℕ} {Ξ : BallMatDist n} (hΞ : Ξ ∈ ballMatSobolev n (k + 1)) :
    (ballSobolevDirichletCalculus n).bergman Ξ =
        ballCV n ((ballSobolevDirichletCalculus n).trTCInv k (ballMatTr n (ballTV n Ξ))) ∧
      (ballSobolevDirichletCalculus n).bergmanCompl Ξ =
        Ξ - ballCV n ((ballSobolevDirichletCalculus n).trTCInv k (ballMatTr n (ballTV n Ξ))) ∧
      ballCV n ((ballSobolevDirichletCalculus n).trTCInv k (ballMatTr n (ballTV n Ξ))) ∈
        ballMatSobolev n (k + 1) :=
  theorem_7 (ballSobolevDirichletCalculus n) hΞ

/-- **[ABBDeSMS14, §3 (iii)], p. 5, on the unit ball for `W₂^{k+½}` data: the Hilbert transform**. For a
circulant matrix `G` of `L²(∂B; ℂ_{2n})` whose matrix function on the sphere (`matToSph`) lies in
`W₂^{k+½}(∂B)`, the Hilbert transform `H = 2c⁻¹ tr C − I` of the calculus of the ball is the
matrix Hermitean Hilbert transform `𝐇` of [BDKDeS08] (principal values on the sphere), and maps
`W₂^{k+½}(∂B)` into itself. -/
theorem section_3_hilbert_ball_sobolev {k : ℕ} {G : HermMatL2 (unitBallDomain (n + 1 + n + 1))}
    (hG : matToSph n G ∈ sphereMatSobolev n (k + 1)) :
    ballHV n (matToSph n G) = matToSph n ((matrixHilbertData _).H G) ∧
      ballHV n (matToSph n G) ∈ sphereMatSobolev n (k + 1) :=
  ⟨(matToSph_matrixHilbert (sphereMatSobolev_mono' (Nat.le_add_left 1 k) hG)).symm, ballHV_mem hG⟩

/-- **[ABBDeSMS14, Theorem 4], p. 6 (Plemelj–Sokhotski), the interior trace, on the unit ball for
`W₂^{k+½}` data**: `P⁺G = c(½I + ½𝐇)G` is the interior normal boundary value of the Cauchy integral
`C_{∂B}[G]`, it is the trace `tr C G` of the Cauchy integral of the calculus of the ball, and it
lies in `W₂^{k+½}(∂B)`. -/
theorem theorem_4_inner_ball_sobolev {k : ℕ} {G : HermMatL2 (unitBallDomain (n + 1 + n + 1))}
    (hG : matToSph n G ∈ sphereMatSobolev n (k + 1)) :
    (HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 _ G Y).1) (pairOf (matPPlus _ G)).1 ∧
      HasInnerBoundaryValueC (fun Y => (matrixCauchyL2 _ G Y).2) (pairOf (matPPlus _ G)).2) ∧
    ballMatTr n (ballCV n (matToSph n G)) = matToSph n (matPPlus _ G) ∧
      matToSph n (matPPlus _ G) ∈ sphereMatSobolev n (k + 1) := by
  rw [← ballMatTr_ballCV_matToSph (sphereMatSobolev_mono' (Nat.le_add_left 1 k) hG)]
  exact ⟨theorem_4_inner _ G, rfl, ballMatTr_mem (ballCV_mem hG)⟩

/-- **[ABBDeSMS14, Theorem 4], p. 6 (Plemelj–Sokhotski), the exterior trace, on the unit ball for
`W₂^{k+½}` data**: `−P⁻G = c(−½I + ½𝐇)G` is the exterior normal boundary value of the Cauchy
integral `C_{∂B}[G]`, and it is the exterior trace `trExt G = c(−½ + ½H)G` of the calculus of the
ball. -/
theorem theorem_4_outer_ball_sobolev {k : ℕ} {G : HermMatL2 (unitBallDomain (n + 1 + n + 1))}
    (hG : matToSph n G ∈ sphereMatSobolev n (k + 1)) :
    ((HasOuterBoundaryValue _ (reF fun Y => (matrixCauchyL2 _ G Y).1)
        (pairOf (-(pairOf (matPMinus _ G)).1)).1 ∧
      HasOuterBoundaryValue _ (imF fun Y => (matrixCauchyL2 _ G Y).1)
        (pairOf (-(pairOf (matPMinus _ G)).1)).2) ∧
    (HasOuterBoundaryValue _ (reF fun Y => (matrixCauchyL2 _ G Y).2)
        (pairOf (-(pairOf (matPMinus _ G)).2)).1 ∧
      HasOuterBoundaryValue _ (imF fun Y => (matrixCauchyL2 _ G Y).2)
        (pairOf (-(pairOf (matPMinus _ G)).2)).2)) ∧
    ballTrExtV n (matToSph n G) = matToSph n (-matPMinus _ G) :=
  ⟨theorem_4_outer _ G, ballTrExtV_matToSph (sphereMatSobolev_mono' (Nat.le_add_left 1 k) hG)⟩

/-- **[ABBDeSMS14, Remark (iv)], p. 5, on the unit ball for `W₂^{k+½}` data**: `C_Γ` maps
`W₂^{k+½}(∂B)` into `W₂^{k+1}(B)`. For a circulant matrix `G` of `L²(∂B; ℂ_{2n})` whose matrix
function on the sphere lies in `W₂^{k+½}(∂B)`, the matrix distribution in `B` whose `L²(B)`
coordinates are, almost everywhere, those of the Hermitian Cauchy integral `C_{∂B}G` of §3 (i)
(`matCauchyCoord`) is the Cauchy integral of the calculus of the ball, and lies in `W₂^{k+1}(B)`. -/
theorem remark_iv_ball_sobolev {k : ℕ} {G : HermMatL2 (unitBallDomain (n + 1 + n + 1))}
    (hG : matToSph n G ∈ sphereMatSobolev n (k + 1)) :
    (∀ ξ, matCoord (ballCV n (matToSph n G)) ξ =ᵐ[volume.restrict (Metric.ball 0 1)]
      matCauchyCoord n G ξ) ∧ ballCV n (matToSph n G) ∈ ballMatSobolev n (k + 1) :=
  ⟨matCoord_ballCV_matToSph (sphereMatSobolev_mono' (Nat.le_add_left 1 k) hG), ballCV_mem hG⟩

end Ball

/-! ## Errata -/

section Errata

variable {n : ℕ}

variable {V B M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup M] (S : DirichletCalculus V B M)

/-- **[ABBDeSMS14, §3.1], p. 7, as printed fails**: `P⁺_Γ + P⁻_Γ = I` does not hold on `L²(Γ)`
(it is `(−1)^{n(n+1)/2}(2i)ⁿ I`, `section_3_1_projections`). -/
theorem section_3_1_printed (D : SmoothDomain (n + 1 + n + 1)) :
    ¬ ∀ G : HermMatL2 D, matPPlus D G + matPMinus D G = G :=
  matPPlus_add_matPMinus_printed

/-- **[ABBDeSMS14, §3.1], p. 7, as printed fails**: `[P^±_Γ]² = P^±_Γ` does not hold on `L²(Γ)`
(it is `(−1)^{n(n+1)/2}(2i)ⁿ P^±_Γ`). -/
theorem section_3_1_sq_printed (D : SmoothDomain (n + 1 + n + 1)) :
    ¬ ∀ G : HermMatL2 D, matPPlus D (matPPlus D G) = matPPlus D G ∧
      matPMinus D (matPMinus D G) = matPMinus D G :=
  matPPlus_sq_printed

/-- **[ABBDeSMS14, Theorem 5], p. 10, as printed fails**: with `c = (−1)^{n(n+1)/2}(2i)ⁿ`, the
printed representation `Ξ = C_Γ G + T_Ω F` of a solution holds only for `Ξ = 0` (it is
`c⁻¹(C_Γ G + T_Ω F)`, `theorem_5_solution`). -/
theorem theorem_5_printed (hc : S.c = hermConst n) {Ξ F : V} {G : B} (hΞ : Ξ ∈ S.W 1)
    (hD : S.D Ξ = F) (ht : S.tr Ξ = G) (h : Ξ = S.C G + S.T F) : Ξ = 0 :=
  S.solution_printed (hc ▸ hermConst_ne_one n) hΞ hD ht h

/-- **[ABBDeSMS14, (7)–(8)], p. 11, as printed fails**: with `c = (−1)^{n(n+1)/2}(2i)ⁿ`,
`𝒟²(T_Ω ℚ T_Ω F) = F` only for `F = 0` (it is `c²F`, `equation_7_8`). -/
theorem equation_7_8_printed (hc : S.c = hermConst n) {F : V} (hF : F ∈ S.W 0)
    (h : S.D (S.D (S.T (S.bergmanCompl (S.T F)))) = F) : F = 0 :=
  S.dirichlet2_zero_printed (hc ▸ hermConst_sq_ne_one n) hF h

/-- **[ABBDeSMS14, Theorem 6], p. 12, as printed fails**: with `c = (−1)^{n(n+1)/2}(2i)ⁿ`,
`Ξ = C_Γ[G] + T_Ω ℙ[𝒟H] + T_Ω ℚ T_Ω[F]` solves `𝒟²Ξ = F` only for `F = 0` (`theorem_6`). -/
theorem theorem_6_printed (hc : S.c = hermConst n) {k : ℕ} {F : V} {G : B} {H : V}
    (hF : F ∈ S.W k) (hH : H ∈ S.W (k + 2)) (htr : S.tr H = G)
    (h : S.D (S.D (S.C G + S.T (S.bergman (S.D H)) + S.T (S.bergmanCompl (S.T F)))) = F) :
    F = 0 :=
  S.dirichlet2_printed (hc ▸ hermConst_sq_ne_one n) hF hH htr h

end Errata

end CliffordAnalysis.ABBDeSMS14
