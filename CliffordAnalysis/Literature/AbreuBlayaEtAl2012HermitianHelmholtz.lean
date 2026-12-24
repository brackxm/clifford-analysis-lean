/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.LogFundamental
public import CliffordAnalysis.Hermitian.BallRiemannCalculus
public import CliffordAnalysis.Hermitian.HelmholtzLiouville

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
  Mitrea; its continuity across `Γ`, `C^K_Γ = C_Γ + W`, the null solutions `C^K_Γ[G₁₂]` and
  Proposition 5 for `ν`-Hölder data are proved on any smooth domain for `n ≥ 2`,
  `section_4_cauchy_null_holder`, `section_4_weak_part`, `proposition_5_inner_holder`,
  `proposition_5_outer_holder`, `section_4_jump_holder`, and on the unit sphere for
  `G₁₂ ∈ C^{0,ν}(S)`, `proposition_5_holder_sphere`); the operator forms on `C^{0,ν}(Γ)` of Propositions 1 and 3 (`proposition_1_calculus`,
  `proposition_3_calculus`), which are proved for smooth functions (`proposition_1`,
  `proposition_3`); the Cauchy formulae for null solutions of `𝒟^𝒦` continuous up to
  `Γ`, in `Ω⁺` and, under the radiation condition, in `Ω⁻`, which the paper uses in "we may assume
  the solution of (11) to be of the form (13)" and in the uniqueness of Theorem 8 (both are proved
  on any smooth domain, `helmMatrixCauchyOut_eq_of_continuous`, `section_5_exterior_cauchy`, and
  are what the calculus asks of `domp`, `domm`); the factorization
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
  [BDKDeS08] (the paper's `C^{0,ν}(Γ)` enters through the calculus), and Theorem 3 also for
  `ν`-Hölder data on any smooth domain (`theorem_3_inner_holder`, `theorem_3_outer_holder`,
  `theorem_3_jump_holder`: limits on the coordinates of the real and imaginary parts, the boundary
  values `P^±[G₁₂]` written through `H` and `H|` as in [BDKDeS08, (4.4)]), and Theorem 4 on
  `C^{0,ν}(Γ)`, `0 < ν < 1`, as Privalov's estimate for `P^±` (`theorem_4_holder`,
  `theorem_4_holder_sphere`: Hölder constant and sup bound in the size `cnorm` of `ℂ_{2n}`; on the
  unit sphere `P^±` and `H_Γ` as operators on `SphereHolder n ν`, `theorem_4_operators_sphere`);
* on distributions `θ_k` is any fundamental solution of `Δ + k²`; the radial profile of the paper's
  outgoing `θ_k` is stated separately (`section_4_theta_k`, `section_4_decay`,
  `section_4_decay_deriv`): the Hankel function enters through its Laplace (Poisson-type)
  integral, `g(r) = ∫₀^∞ e^{−r(t − ik)} (t² − 2ikt)^{n−3/2} dt / Γ(2n − 1)` in `ℝ^{2n}`
  (`helmRadialOut`), in place of `(−(2πr)⁻¹ ∂_r)^{n−1}(−(i/4) H^{(1)}_0(kr))`, with the radial
  equation, the normalization of a fundamental solution at the origin, the decay
  `O(|X|^{−(2n−1)/2})` of `θ_k` and of its derivative and the radiation condition at infinity;
  the asymptotics (7)–(8) at the origin to the printed order are not stated, but the consequence the
  paper draws from them, `E_k − E` and `E|_k − E|` of order `O(|X|^{2−2n})`, is proved directly, for
  both parts of `𝓔_K − 𝓔`, for `n ≥ 2` (`section_4_weak_singularity`). The printed
  `θ_k(X) = θ(X) + O(|X|^{−2n+4})` (p. 9, checked on the page image) fails for `n = 1`, where
  `θ_k − θ` tends to a nonzero constant (from `Y₀`), and for `n = 2`, where `θ_k − θ` carries a
  `k² log|X|` term; the library has no expansion of Bessel `Y` or Hankel functions at the origin, so
  this is recorded here, not refuted in Lean. **The paper's `n = 1` (`ℝ²`) is not covered**: there
  `θ` and `θ_k` are logarithmic at the origin, so the printed `θ = O(|X|^{−2n+2})` (p. 9, stated for
  all `n`, checked on the page image) is `O(1)` and fails (`section_4_theta_printed`), and
  `𝓔_K − 𝓔` grows like `log|X|`; it is still weakly singular, and the paper's conclusions would
  follow from a logarithmic bound, but the library's
  chain needs `N = 2n − 1 ≥ 2`: the radial bounds at the origin (`exists_abs_radial_le`,
  `exists_abs_radial_deriv_sub_le`, `exists_radial_bounds_le`, `exists_abs_radial_sub_le`, all with
  `2 ≤ N`, `ODE/RadialOrigin.lean`), the kernel of `D − μ` near the origin
  (`Hardy/DiracEigenOrigin.lean`), the weak singularity and its Lipschitz form
  (`Hermitian/HelmholtzWeakSingularity.lean`, `Hermitian/HelmholtzHolderCauchy.lean`), and with them
  `W` (`Hermitian/HelmholtzWeakHolder.lean`) and the ball calculus (`hn : 1 ≤ n`, the paper's
  `n ≥ 2`, threaded through ten modules), each of which would need a logarithmic version. The matrix kernel
  `𝓔_K = −(E_k + iE|_k)` of this outgoing `θ_k`, `E_k = 1 ⊗ E_re + i ⊗ E_im` with `E_re`, `E_im`
  from the real and imaginary parts of the profile (`section_4_kernel_outgoing`), satisfies
  Propositions 1–3 for smooth functions (`proposition_1_outgoing`, `proposition_2_outgoing`,
  `proposition_3_outgoing`), for `k ≠ 0`;
* `H^K_Γ` is normalized as `H_Γ + (2/c)W`, so that the boundary values are `c(±½ + ½H^K_Γ)`
  (Proposition 5) and `(H^K_Γ)² = 1` (Theorem 5); the printed `2∫_Γ 𝓔_K N ·` carries the constant
  factor of `N`, which the paper leaves unspecified ("up to a constant factor"). `P⁻_K` is the limit
  from `Ω⁻`, so the "mutually complementary projection operators" of p. 13 are `P⁺_K − P⁻_K = c`,
  `(P⁺_K)² = cP⁺_K`, `(P⁻_K)² = −cP⁻_K`, `P^±_K P^∓_K = 0`;
* the proof of Theorem 5 ("`H^K_Γ` coincides with `H_Γ` up to a compact operator") gives the bound;
  the involution is proved from `(P⁺_K)² = cP⁺_K`, i.e. from the Cauchy formula in `Ω⁺`; on the unit
  sphere the compactness of `W` on `C^{0,ν}(S)` is proved (`theorem_5_compact_sphere`, `n ≥ 2`);
* Theorem 6 is stated for any normed space (`L^p(Γ)` with `H_Γ` and `W` bounded); the constant is
  not tracked in `p`;
* **Remark 2 and Proposition 4: the printed decay `O(|X|^{−(2n−1)/2})` is read as
  `o(|X|^{−(2n−1)/2})`** (p. 10 and p. 12, checked on the page images): with the printed decay
  Rellich's lemma fails, `|X|^{1−n} J_{n−1}(k|X|)` being an entire solution with that decay (not
  refuted in Lean: the library has no Bessel function `J`). Remark 2 is stated in the form of the
  lemma the paper cites (McIntosh–Mitrea, Lemma 8.1): a solution of (2) of class `C²` outside a
  ball `|X| ≤ R₀`, with values in any real normed space, with `∫_{|X|=R} |g|² dσ → 0`, vanishes
  outside the ball (`remark_2`); it covers `g = o(|X|^{−(2n−1)/2})` uniformly in the direction, and
  its proof (`ClassicalAnalysis/PDE/HelmholtzRellich.lean`) expands `g` on spheres in spherical
  harmonics, each coefficient solving the radial equation, whose decaying solutions vanish by an
  energy argument (`ClassicalAnalysis/ODE/RadialDecay.lean`); no Bessel function enters.
  Proposition 4 is proved for smooth `G₁₂` on `ℝ^{2n}` with entries `o(|X|^{−(2n−1)/2})` uniformly in
  the direction, in the norm of `ℂ_{2n}` as an operator algebra (`proposition_4_smooth`). On matrix
  distributions it is proved from Rellich's lemma taken as a hypothesis on a class `Dec` of
  decaying distributions (`proposition_4`): the library's distributions are linear functionals on
  the test functions with no regularity theorem for `Δ + k²`, so a decay condition has no meaning
  for them until they are known to be functions;
* **the classes of the calculus**: each identity of the calculus holds on the class on which the
  paper uses it (no single class of functions is closed under `𝒟^𝒦`, `T^K_Ω`, `C^K_Γ` and carries
  a boundary value): Propositions 1 and 3 on `C¹(Ω̄)` (`dom`; `proposition_3_calculus` takes
  `G₁₂ ∈ C¹(Ω̄)`, as Theorem 7 does), the factorization (4)–(5) for `J₁₂` with
  `𝒟^𝒦 J₁₂ ∈ C¹(Ω̄)` (the `J₁₂ = T^K G₁₂ + F₁₂` of Theorem 7), the Cauchy formulae for null
  solutions continuous up to `Γ` with a `C^{0,ν}` boundary value (`domp`; in `Ω⁻` also under the
  radiation condition, `domm`), and `C^K_Γ[g]` in these classes (Proposition 5). The paper uses
  these domains implicitly; in the statements they are hypotheses: the clauses on null solutions in
  `section_4_projections` and `equation_13_14` are for null solutions in `domp`, `domm`, and the
  solutions of the Riemann problem (11) are continuous up to `Γ` from both sides (`equation_11`), as
  the paper's boundary values `[Φ]^±` presuppose;
* **on the unit ball every hypothesis of the calculus is a theorem** (`ballRiemannCalculus`, `n ≥ 2`
  (the library's `n ≥ 1`), `k ≠ 0`, `0 < ν < 1`), so Propositions 2 and 5, Theorems 5 and 7–9 and
  Corollary 2 hold there unconditionally (`proposition_2_ball`, `proposition_5_ball`,
  `theorem_5_ball`, `corollary_2_ball`, `theorem_7_ball`, `theorem_8_ball`, `theorem_9_ball`).
  The choices: matrix functions smooth in `B` (outside `B̄`), in the diagonal coordinates
  `(g₁ + g₂, g₁ − g₂)` (`smoothMatFun`); `C¹(Ω̄)` read as the functions smooth in `B` that agree there
  with one of class `C¹` near `B̄` (`ballDom`); `T^K_B` acting by its integral on the functions smooth
  and bounded in `B` and extended along a complement; `domp` the functions with a boundary value in
  `C^{0,ν}(S)` from `B`, the boundary values extended along a complement invariant under the
  constant circulant matrices; `domm` the functions outside `B̄` with a boundary value in
  `C^{0,ν}(S)` that are radiating (`radiatingSubmodule`), so Theorems 8–9 on the ball state
  uniqueness among all radiating solutions;
* **"vanishes at infinity"** (§5) is read as the radiation condition `IsHelmRadiating`:
  `G₁₂ = O(|X|^{−(2n−1)/2})` and `(1 + iX̂)(g₁ − g₂)`, `(1 + iX̂|)(g₁ + g₂)` of order
  `o(|X|^{−(2n−1)/2})` uniformly in the direction (the Sommerfeld condition for the parts, null
  solutions of `∂_X + k` and `∂_{X|} + k`); with the printed decay alone uniqueness fails (see
  Proposition 4). The exterior Cauchy integrals satisfy it (`section_5_cauchy_radiating`), and for
  radiating null solutions continuous up to `Γ` the Cauchy formula in `Ω⁻` holds on any smooth
  domain (`section_5_exterior_cauchy`, Sommerfeld's argument on the shell between `Γ` and a large
  sphere), on the ball with Hölder boundary values (`section_5_exterior_cauchy_ball`);
* Theorem 7: `G ∈ C¹(Ω̄)` (`dom`), as printed;
* Theorem 8: the constant matrix `G` lies in the commutative ring `A` of constant circulant matrices
  that commute with `𝒟^𝒦`, `C^K_Γ` and the boundary values (complex entries), as the proof's "(12)
  belongs to `HM^𝒦(Ω^±)`" and its uniqueness argument use; uniqueness is proved by the Cauchy
  formulae rather than Proposition 4;
* Theorem 9: `C^{0,ν}(Γ)` is a complete normed ring (`‖GΦ‖ ≤ ‖G‖‖Φ‖`, as the proof uses), and
  `‖c‖ ≥ 1` (`‖hermConst n‖ = 2^{n+1}`), so that `c_Γ‖G − 1‖ < 1` makes the corrected `χ_K` a
  contraction; on the unit sphere this space is built (`section_5_holder_sphere`: the circulant
  matrix functions with `ν`-Hölder entries, with values normed by the operator norm of left
  multiplication in `ℂ_{2n}`);
* not stated: §1; the recalled §2 basics proved where they first appeared ([BDKDeS08],
  [BDKDeSPS09], [BDeSLES09]); Remark 1, Remark 3's text and Remark 5 (the `L^p` versions, which the
  paper only announces), Remark 4 (forthcoming work); the remark that `𝓔_K`, `𝓔*_K` are not
  fundamental solutions of `∂_Z + K`, `∂_{Z†} − K†`.

The section *Errata* states the printed forms the library refutes:
Proposition 1 with `𝒟` for `𝒟^𝒦` (p. 11), the matrix `𝓔_K − 𝓔` in the proof of Proposition 5
(p. 12; it is its negative), the solution (12) of Theorem 8 (p. 14; it is `c⁻¹ X C^K_Γ[G⁻¹F]`), the
jump `φ = [Φ]⁺ − [Φ]⁻` and the equation (15) (p. 15; they are `cφ = …`), and the behaviour
`θ = O(|X|^{−2n+2})` of the fundamental solution of the Laplacian at the origin for `n = 1` (p. 9; in
`ℝ²`, `θ = ln|X|/(2π)` is unbounded there).

This file is [ABBDeSS12b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set ClassicalAnalysis

open Classical

open scoped TensorProduct SchwartzMap Laplacian Topology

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

/-- **[ABBDeSS12b, Theorem 3], p. 7, `Ω⁺`, for `ν`-Hölder data**, `0 < ν ≤ 1`: for `g₁`, `g₂` with
real and imaginary parts `ν`-Hölder on `Γ`, `C_Γ[G₁₂] → P⁺[G₁₂]` as `Y → ξ ∈ Γ` in `Ω⁺`,
unrestricted approach, on the coordinates of the real and imaginary parts of both entries. -/
theorem theorem_3_inner_holder (D : SmoothDomain (n + 1 + n + 1)) {L ν : NNReal} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸}
    (h : IsHolderPair D L ν g₁ g₂) {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))}
    (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).1) (nhdsWithin (𝔢 ξ) (domainInner D))
        (matCauchyPlus D g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).2) (nhdsWithin (𝔢 ξ) (domainInner D))
        (matCauchyPlus D g₁ g₂ ξ).2 :=
  tendstoC_matrixCauchy_domainInner hν hν1 h hξ

/-- **[ABBDeSS12b, Theorem 3], p. 7, `Ω⁻`, for `ν`-Hölder data**: `C_Γ[G₁₂] → P⁻[G₁₂]` as
`Y → ξ ∈ Γ` in `Ω⁻`. -/
theorem theorem_3_outer_holder (D : SmoothDomain (n + 1 + n + 1)) {L ν : NNReal} (hν : 0 < ν)
    (hν1 : ν ≤ 1) {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸}
    (h : IsHolderPair D L ν g₁ g₂) {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))}
    (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).1) (nhdsWithin (𝔢 ξ) (domainOuter D))
        (matCauchyMinus D g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (matrixCauchy D g₁ g₂ Y).2) (nhdsWithin (𝔢 ξ) (domainOuter D))
        (matCauchyMinus D g₁ g₂ ξ).2 :=
  tendstoC_matrixCauchy_domainOuter hν hν1 h hξ

/-- **[ABBDeSS12b, Theorem 3], p. 7, the jump**: `P⁺[G₁₂] − P⁻[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂`. -/
theorem theorem_3_jump_holder (D : SmoothDomain (n + 1 + n + 1))
    (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸)
    (ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    matCauchyPlus D g₁ g₂ ξ - matCauchyMinus D g₁ g₂ ξ =
      (hermConst n • g₁ ξ, hermConst n • g₂ ξ) :=
  matCauchyPlus_sub_matCauchyMinus D g₁ g₂ ξ

/-- **[ABBDeSS12b, Theorems 3–4], pp. 6–7, on `C^{0,ν}(Γ)`, `0 < ν < 1`** (Privalov): for densities
whose parts are `ν`-Hölder with constant `L` and bounded by `M` on `Γ`, both entries of the boundary
values `P^±[G₁₂]` (hence of `H_Γ = 2c⁻¹P⁺ − 1`) are `ν`-Hölder and bounded on `Γ` with constant
`C(M + L)`, in the size `cnorm` of `ℂ_{2n}`. -/
theorem theorem_4_holder (D : SmoothDomain (n + 1 + n + 1)) {ν : NNReal} (hν : 0 < ν)
    (hν1 : ν < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (L : NNReal) (M : ℝ),
      0 ≤ M → IsHolderPair D L ν g₁ g₂ →
      (∀ ζ ∈ D.boundary, ‖euclideanCliffordCoordinateEquiv _ (reF g₁ ζ)‖ ≤ M ∧
        ‖euclideanCliffordCoordinateEquiv _ (imF g₁ ζ)‖ ≤ M ∧
        ‖euclideanCliffordCoordinateEquiv _ (reF g₂ ζ)‖ ≤ M ∧
        ‖euclideanCliffordCoordinateEquiv _ (imF g₂ ζ)‖ ≤ M) →
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyPlus D g₁ g₂ ξ).1) ∧
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyPlus D g₁ g₂ ξ).2) ∧
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyMinus D g₁ g₂ ξ).1) ∧
      IsHolderBound D ν (C * (M + L)) (fun ξ => (matCauchyMinus D g₁ g₂ ξ).2) :=
  exists_isHolderBound_matCauchyPlus D hν hν1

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

/-- **[ABBDeSS12b, Proposition 4], p. 12 (Liouville), on matrix distributions**: a null solution of
`𝒟^𝒦` on `ℝ^{2n}` whose entries decay vanishes, from Rellich's lemma (Remark 2) for the decay class
`Dec`; for functions the hypothesis is discharged (`proposition_4_smooth`). -/
theorem proposition_4 {k : ℝ} (Dec : 𝒟' → Prop)
    (rellich : ∀ T, Dec T → helmholtzD n k T = 0 → T = 0) {T : 𝒟' × 𝒟'} (h1 : Dec T.1)
    (h2 : Dec T.2) (h : hermMatDiracKD n k T = 0) : T = 0 :=
  hermMatDiracKD_liouville Dec rellich h1 h2 h

end Distributions

/-! ## §4: the outgoing radial profile of `θ_k` ([ABBDeSS12b, §4], pp. 9–10) -/

section Radial

variable (n : ℕ)

/-- **[ABBDeSS12b, §4], p. 9**: the radial profile `g` of the outgoing fundamental solution
`θ_k(X) = −g(|X|)/σ` of `Δ + k²` in `ℝ^{2n}` (the paper's `n` written `n + 1`), the Hankel-type
function `helmRadialOut (2n − 1) k`: `g'' + ((2n − 1)/r) g' + k² g = 0` on `(0, ∞)`, with
`r^{2n−1} g'(r) → −1` and `r^{2n−1} g(r) → 0` as `r → 0⁺`. -/
theorem section_4_theta_k {k : ℝ} (hk : k ≠ 0) :
    (∀ r ∈ Ioi (0 : ℝ), HasDerivAt (helmRadialOut (n + 1 + n) k)
        (helmRadialOutDeriv (n + 1 + n) k r) r ∧
      HasDerivAt (helmRadialOutDeriv (n + 1 + n) k)
        (-((((n + 1 + n : ℕ) : ℝ) / r : ℝ) : ℂ) * helmRadialOutDeriv (n + 1 + n) k r -
          ((k ^ 2 : ℝ) : ℂ) * helmRadialOut (n + 1 + n) k r) r) ∧
    Filter.Tendsto (fun r : ℝ => ((r ^ (n + 1 + n) : ℝ) : ℂ) * helmRadialOutDeriv (n + 1 + n) k r)
      (nhdsWithin 0 (Ioi 0)) (nhds (-1)) ∧
    Filter.Tendsto (fun r : ℝ => ((r ^ (n + 1 + n) : ℝ) : ℂ) * helmRadialOut (n + 1 + n) k r)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  helmRadialOut_spec (n + 1 + n) (by omega) hk

/-- **[ABBDeSS12b, §4], p. 10**: the decay `O(|X|^{−(2n−1)/2})` of `θ_k` at infinity, and the
radiation condition `g'(r) − ikg(r) = O(r^{−(2n+1)/2})` that makes it outgoing. -/
theorem section_4_decay {k : ℝ} (hk : k ≠ 0) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ‖helmRadialOut (n + 1 + n) k r‖ ≤ C * (r ^ (((n + 1 + n : ℕ) : ℝ) / 2))⁻¹ ∧
      ‖helmRadialOutDeriv (n + 1 + n) k r - (k : ℂ) * Complex.I * helmRadialOut (n + 1 + n) k r‖ ≤
        C * (r ^ (((n + 1 + n : ℕ) : ℝ) / 2 + 1))⁻¹ :=
  helmRadialOut_decay (n + 1 + n) (by omega) hk

/-- **[ABBDeSS12b, §4], p. 10**: the derivative of the radial profile, hence `E_k`, `E|_k` and
`𝓔_K`, decays like `|X|^{−(2n−1)/2}` at infinity. -/
theorem section_4_decay_deriv {k : ℝ} (hk : k ≠ 0) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      ‖helmRadialOutDeriv (n + 1 + n) k r‖ ≤ C * (r ^ (((n + 1 + n : ℕ) : ℝ) / 2))⁻¹ :=
  exists_norm_helmRadialOutDeriv_le (n + 1 + n) (by omega) hk

end Radial

/-! ## §5: the Hölder algebra of the sphere ([ABBDeSS12b, §5], p. 15) -/

/-- **[ABBDeSS12b, Theorem 9], proof, p. 15**: on the unit sphere `Γ = S` of `ℝ^{2n}`, the space
`C^{0,ν}(Γ)` of circulant matrix functions with `ν`-Hölder entries (`SphereHolder n ν`, in
diagonal coordinates) is complete with `‖GΦ‖ ≤ ‖G‖‖Φ‖`, its product the product of circulant
matrices, pointwise on first rows. -/
theorem section_5_holder_sphere (n : ℕ) (ν : NNReal) :
    CompleteSpace (SphereHolder n ν) ∧ (∀ G Φ : SphereHolder n ν, ‖G * Φ‖ ≤ ‖G‖ * ‖Φ‖) ∧
      ∀ (G Φ : SphereHolder n ν) U,
        SphereHolder.row (G * Φ) U = circMul (SphereHolder.row G U) (SphereHolder.row Φ U) :=
  ⟨inferInstance, norm_mul_le, SphereHolder.row_mul⟩

/-- **[ABBDeSS12b, Theorem 3] on the unit sphere for `G₁₂ ∈ C^{0,ν}(S)`**, `0 < ν ≤ 1` (the first
row extended by `0` off `S`, `sphereRow`): `C_Γ[G₁₂] → P^±[G₁₂]` from inside and outside the ball,
unrestricted approach, and `P⁺ − P⁻ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂` on `S`. -/
theorem theorem_3_holder_sphere {n : ℕ} {ν : NNReal} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (f : SphereHolder n ν) (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1) :
    (TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).1)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainInner (unitBallDomain _)))
        (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).2)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainInner (unitBallDomain _)))
        (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).2) ∧
    (TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).1)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainOuter (unitBallDomain _)))
        (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y => (matrixCauchy (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 Y).2)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainOuter (unitBallDomain _)))
        (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U).2) ∧
    matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U -
        matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U =
      (hermConst n • (SphereHolder.row f U).1, hermConst n • (SphereHolder.row f U).2) :=
  tendstoC_matrixCauchy_sphereHolder hν hν1 f U

/-- **[ABBDeSS12b, Theorems 3–4] on `C^{0,ν}(S)`, the unit sphere, `0 < ν < 1`** (Privalov): for
`G₁₂ ∈ C^{0,ν}(S)` both entries of `P^±[G₁₂]` are `ν`-Hölder and bounded on `S` with constant
`C‖G₁₂‖`, in the size `cnorm` of `ℂ_{2n}`: `P^±` and `H_Γ` are bounded on `C^{0,ν}(S)`. -/
theorem theorem_4_holder_sphere {n : ℕ} {ν : NNReal} (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SphereHolder n ν,
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).1) ∧
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).2) ∧
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).1) ∧
      IsHolderBound (unitBallDomain _) ν (C * ‖f‖)
        (fun ξ => (matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 ξ).2) :=
  exists_isHolderBound_matCauchyPlus_sphereHolder hν hν1

/-- **[ABBDeSS12b, Theorems 3–4] on `C^{0,ν}(S)`, `0 < ν < 1`: `P^±` and `H_Γ` as continuous linear
operators** (`sphereHolderPPlus`, `sphereHolderPMinus`, `sphereHolderHilbert = 2c⁻¹P⁺ − I`): the
first rows of `P^±[G₁₂]` are the boundary values of Theorem 3, and `P^± = c(±½I + ½H_Γ)`. -/
theorem theorem_4_operators_sphere {n : ℕ} {ν : NNReal} (hν : 0 < ν) (hν1 : ν < 1)
    (f : SphereHolder n ν) (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1) :
    SphereHolder.row (sphereHolderPPlus hν hν1 f) U =
        matCauchyPlus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U ∧
      SphereHolder.row (sphereHolderPMinus hν hν1 f) U =
        matCauchyMinus (unitBallDomain _) (sphereRow f).1 (sphereRow f).2 U ∧
      sphereHolderPPlus hν hν1 f =
        hermConst n • ((1 / 2 : ℂ) • f + (1 / 2 : ℂ) • sphereHolderHilbert hν hν1 f) ∧
      sphereHolderPMinus hν hν1 f =
        hermConst n • (-(1 / 2 : ℂ) • f + (1 / 2 : ℂ) • sphereHolderHilbert hν hν1 f) :=
  ⟨row_sphereHolderPPlus hν hν1 f U, row_sphereHolderPMinus hν hν1 f U, sphereHolderPPlus_eq hν hν1 f⟩

/-- **[ABBDeSS12b, Proposition 5] on the unit sphere for `G₁₂ ∈ C^{0,ν}(S)`**, `0 < ν ≤ 1`, `n ≥ 2`
(here `n + 1`, `n ≥ 1`), `k ≠ 0`: the outgoing `C^K_Γ[G₁₂]` is Helmholtz H-monogenic off `S`, tends
to `P^±_K[G₁₂] = P^±[G₁₂] + W[G₁₂]` from inside and outside the ball, unrestricted approach, and
`P⁺_K − P⁻_K = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂` on `S`. -/
theorem proposition_5_holder_sphere {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) {ν : NNReal}
    (hν : 0 < ν) (hν1 : ν ≤ 1) (f : SphereHolder n ν)
    (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1) :
    (∀ Y ∉ domainBoundary (unitBallDomain (n + 1 + n + 1)),
      IsHelmholtzHMonogenicAt k
        (fun Y => (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).1)
        (fun Y => (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).2)
        Y) ∧
    (TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).1)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainInner (unitBallDomain _)))
        (helmCauchyPlusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).2)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainInner (unitBallDomain _)))
        (helmCauchyPlusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).2) ∧
    (TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).1)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainOuter (unitBallDomain _)))
        (helmCauchyMinusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).1 ∧
      TendstoC (fun Y =>
        (helmMatrixCauchyOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 Y).2)
        (nhdsWithin (euclideanSpaceEquiv _ U) (domainOuter (unitBallDomain _)))
        (helmCauchyMinusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U).2) ∧
    helmCauchyPlusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U -
        helmCauchyMinusOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2 U =
      (hermConst n • (SphereHolder.row f U).1, hermConst n • (SphereHolder.row f U).2) :=
  tendstoC_helmMatrixCauchyOut_sphereHolder hn hk hν hν1 f U

/-- **[ABBDeSS12b, proof of Theorem 5], p. 13, on `C^{0,ν}(S)`, `0 < ν < 1`**: the weakly singular
part `W[G₁₂] = ∫_S −(𝓔_K − 𝓔)(U − Z) dΣ G₁₂` is a compact operator on `C^{0,ν}(S)`
(`sphereHolderW`, first row `helmWeakOut`), so `H^K_Γ = H_Γ + (2/c)W` coincides with `H_Γ` up to a
compact operator, `n ≥ 2` (here `n + 1`, `n ≥ 1`), `k ≠ 0`. -/
theorem theorem_5_compact_sphere {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) {ν : NNReal}
    (hν : 0 < ν) (hν1 : ν < 1) :
    IsCompactOperator (sphereHolderW k hn hk hν hν1) ∧
      ∀ (f : SphereHolder n ν) (U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) 1),
        SphereHolder.row (sphereHolderW k hn hk hν hν1 f) U =
          helmWeakOut n (unitBallDomain _) k (sphereRow f).1 (sphereRow f).2
            (euclideanSpaceEquiv _ U) :=
  ⟨isCompactOperator_sphereHolderW hn hk hν hν1, row_sphereHolderW hn hk hν hν1⟩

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

/-- **[ABBDeSS12b, Remark 2], p. 10 (Rellich's lemma)**, in the form of McIntosh–Mitrea, Lemma 8.1,
to which the paper refers: for real `k ≠ 0`, a solution `g` of the Helmholtz equation (2) of class
`C²` on `|X| > R₀ ≥ 0`, with values in a real normed space, for which
`∫_{|X| = R} |g|² dσ = R^{2n−1} ∫_S |g(Rω)|² dσ(ω) → 0` as `R → ∞`, vanishes on `|X| > R₀`; the
printed decay `O(|X|^{−(2n−1)/2})` is read as `o(|X|^{−(2n−1)/2})`. -/
theorem remark_2 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k R₀ : ℝ} (hk : k ≠ 0)
    (hR₀ : 0 ≤ R₀) {g : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → V}
    (hg : ContDiffOn ℝ 2 g {X | R₀ < ‖X‖}) (hH : ∀ X, R₀ < ‖X‖ → Δ g X + (k ^ 2) • g X = 0)
    (hL : Filter.Tendsto (fun R => R ^ (n + 1 + n) *
      ∫ ω, ‖g (R • (ω : EuclideanSpace ℝ (Fin (n + 1 + n + 1))))‖ ^ 2 ∂sphereMeasure (n + 1 + n + 1))
      Filter.atTop (𝓝 0)) {X : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hX : R₀ < ‖X‖) : g X = 0 :=
  eq_zero_of_helmholtz_of_tendsto_sphere (by omega) hk hR₀ hg hH hL hX

/-- **[ABBDeSS12b, Proposition 4], p. 12 (Liouville), for functions**: for real `k ≠ 0`, a smooth
`G₁₂ = [[g₁, g₂], [g₂, g₁]] ∈ HM^𝒦(ℝ^{2n})` whose entries are `o(|X|^{−(2n−1)/2})` uniformly in the
direction (the printed `O`, read as `o`), in the norm of `ℂ_{2n}` as an operator algebra, is `0`:
`g₁ − g₂` and `g₁ + g₂` are null solutions of `∂_X + k` and `∂_{X|} + k`, so they solve (2) and
Rellich's lemma (`remark_2`) applies. -/
theorem proposition_4_smooth {k : ℝ} (hk : k ≠ 0) {g₁ g₂ : 𝔼 → 𝔸} (h₁ : PartsSmoothOn g₁ univ)
    (h₂ : PartsSmoothOn g₂ univ) (hM : ∀ X, IsHelmholtzHMonogenicAt k g₁ g₂ X)
    (hdec : ∀ ε > 0, ∃ R, ∀ X : 𝔼, R ≤ euclideanNorm X →
      ‖CliffordOpAlg.equiv _ (g₁ X)‖ + ‖CliffordOpAlg.equiv _ (g₂ X)‖ ≤
        ε * (euclideanNorm X ^ (((n + 1 + n : ℕ) : ℝ) / 2))⁻¹) :
    g₁ = 0 ∧ g₂ = 0 :=
  helmholtzHMonogenic_liouville hk h₁ h₂ hM hdec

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

/-- **[ABBDeSS12b, §4, pp. 9–10], the outgoing kernels**: for the outgoing `θ_k` (the Hankel
function through its integral), `E_k = 1 ⊗ E_re + i ⊗ E_im`, `𝓔_K = −(E_k + iE|_k)`,
`𝓔*_K = E_k − iE|_k`. -/
theorem section_4_kernel_outgoing (k : ℝ) (x : 𝔼) :
    helmKernelOut n k x = -(helmFundOut n k x + Complex.I • helmFundOutJ n k x) ∧
      helmKernelStarOut n k x = helmFundOut n k x - Complex.I • helmFundOutJ n k x :=
  ⟨helmKernelOut_eq k x, helmKernelStarOut_eq k x⟩

/-- **[ABBDeSS12b, §4, after (7)–(8), pp. 9–10], the weak singularity**: near the origin
`E_k − E` and `E|_k − E|` behave as `O(|X|^{2−2n})`; for the outgoing kernel both parts of
`𝓔_K − 𝓔 ∈ ℂ_{2n}` are `O(|X|^{2−2n})`, in `ℝ^{2n}` with the paper's `n ≥ 2` (here `n + 1`,
`n ≥ 1`), `k ≠ 0`. -/
theorem section_4_weak_singularity (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0) :
    ∃ C, ∀ x : 𝔼, x ≠ 0 → euclideanNorm x ≤ 1 →
      ‖euclideanCliffordCoordinateEquiv _ (complexifyRe (helmKernelOut n k x - hermKernel x))‖ ≤
          C * (euclideanNorm x ^ (2 * n))⁻¹ ∧
        ‖euclideanCliffordCoordinateEquiv _ (complexifyIm (helmKernelOut n k x - hermKernel x))‖ ≤
          C * (euclideanNorm x ^ (2 * n))⁻¹ :=
  exists_norm_helmKernelOut_sub_hermKernel_le hn hk

/-- **[ABBDeSS12b, Proposition 1], p. 11, for the outgoing kernel**: `C^K_Γ[G₁₂] + T^K_Ω[𝒟^𝒦 G₁₂]`
is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω⁺` and `0` in `Ω⁻`, on first rows, `k ≠ 0`. -/
theorem proposition_1_outgoing (D : SmoothDomain (n + 1 + n + 1)) {k : ℝ} (hk : k ≠ 0) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    (∀ Y ∈ domainInner D, helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) = (hermConst n • g₁ Y, hermConst n • g₂ Y)) ∧
    ∀ Y ∈ domainOuter D, helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) = 0 :=
  ⟨fun _ hY => helmCauchyPompeiuOut_inner D hk hY hU hsub hg₁ hg₂,
    fun _ hY => helmCauchyPompeiuOut_outer D hk hY hU hsub hg₁ hg₂⟩

/-- **[ABBDeSS12b, Proposition 2], p. 11, for the outgoing kernel**: for `G₁₂` of class `C¹` near
`closure Ω⁺` and Helmholtz H-monogenic in `Ω⁺`, `C^K_Γ[G₁₂]` is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω⁺`
and `0` in `Ω⁻`, `k ≠ 0`. -/
theorem proposition_2_outgoing (D : SmoothDomain (n + 1 + n + 1)) {k : ℝ} (hk : k ≠ 0) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    (∀ Y ∈ domainInner D, helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      (hermConst n • g₁ Y, hermConst n • g₂ Y)) ∧
    ∀ Y ∈ domainOuter D, helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y = 0 :=
  ⟨fun _ hY => helmMatrixCauchyOut_eq_of_isHelmholtzHMonogenicAt D hk hY hU hsub hg₁ hg₂ hmon,
    fun _ hY => helmMatrixCauchyOut_eq_zero_of_isHelmholtzHMonogenicAt D hk hY hU hsub hg₁ hg₂ hmon⟩

/-- **[ABBDeSS12b, Proposition 3], p. 12, for the outgoing kernel**: for `G₁₂` of class `C¹` on a
bounded open `Ω` and bounded there, `𝒟^𝒦 T^K_Ω[G₁₂]` is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω` and `0`
off `closure Ω`, on first rows, `k ≠ 0`. -/
theorem proposition_3_outgoing {k : ℝ} (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) {x : 𝔼} (hx : x ∈ Ω ∨ x ∉ closure Ω) :
    helmDiracRow n k (helmMatTeodOut n k Ω g₁ g₂).1 (helmMatTeodOut n k Ω g₁ g₂).2 x =
      (hermConst n • Ω.indicator g₁ x, hermConst n • Ω.indicator g₂ x) :=
  helmMatTeodOut_spec hk hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx

/-- **[ABBDeSS12b, §4, p. 12], null solutions for continuous densities**: for `g₁`, `g₂` with
continuous real and imaginary parts on `Γ` (in particular `ν`-Hölder), the outgoing `C^K_Γ[G₁₂]` is
Helmholtz H-monogenic in `Ω⁺` and in `Ω⁻`, `k ≠ 0`. -/
theorem section_4_cauchy_null_holder (D : SmoothDomain (n + 1 + n + 1)) {k : ℝ} (hk : k ≠ 0)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸} (hg₁ : CCont D.boundary g₁)
    (hg₂ : CCont D.boundary g₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsHelmholtzHMonogenicAt k (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).1)
      (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).2) Y :=
  isHelmholtzHMonogenicAt_helmMatrixCauchyOut hk hg₁ hg₂ hY

/-- **[ABBDeSS12b, proof of Proposition 5], p. 12, the weakly singular part**: for continuous
densities, `W[G₁₂] = ∫_Γ −(𝓔_K − 𝓔)(Y − Z) dΣ G₁₂` is continuous on `ℝ^{2n}`, across `Γ`, and
`C^K_Γ = C_Γ + W` off `Γ`, `n ≥ 2` (here `n + 1`, `n ≥ 1`), `k ≠ 0`. -/
theorem section_4_weak_part (D : SmoothDomain (n + 1 + n + 1)) (hn : 1 ≤ n) {k : ℝ} (hk : k ≠ 0)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸} (hg₁ : CCont D.boundary g₁)
    (hg₂ : CCont D.boundary g₂) :
    (CCont univ (fun Y => (helmWeakOut n D k g₁ g₂ Y).1) ∧
      CCont univ (fun Y => (helmWeakOut n D k g₁ g₂ Y).2)) ∧
    ∀ Y ∉ domainBoundary D,
      helmMatrixCauchyOut n D k g₁ g₂ Y = matrixCauchy D g₁ g₂ Y + helmWeakOut n D k g₁ g₂ Y :=
  ⟨(helmWeakOut_spec hn hk hg₁ hg₂).2, fun _ hY => helmMatrixCauchyOut_eq_add hn hk hg₁ hg₂ hY⟩

/-- **[ABBDeSS12b, Proposition 5], p. 12, `Ω⁺`, for `ν`-Hölder data**, `0 < ν ≤ 1`: the outgoing
`C^K_Γ[G₁₂] → P⁺_K[G₁₂] = P⁺[G₁₂] + W[G₁₂]` as `Y → ξ ∈ Γ` in `Ω⁺`, unrestricted approach,
`n ≥ 2` (here `n + 1`, `n ≥ 1`), `k ≠ 0`. -/
theorem proposition_5_inner_holder (D : SmoothDomain (n + 1 + n + 1)) (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≠ 0) {L ν : NNReal} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸} (h : IsHolderPair D L ν g₁ g₂)
    {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).1) (nhdsWithin (𝔢 ξ) (domainInner D))
        (helmCauchyPlusOut n D k g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).2)
        (nhdsWithin (𝔢 ξ) (domainInner D)) (helmCauchyPlusOut n D k g₁ g₂ ξ).2 :=
  tendstoC_helmMatrixCauchyOut_domainInner hn hk hν hν1 h hξ

/-- **[ABBDeSS12b, Proposition 5], p. 12, `Ω⁻`, for `ν`-Hölder data**:
`C^K_Γ[G₁₂] → P⁻_K[G₁₂] = P⁻[G₁₂] + W[G₁₂]` as `Y → ξ ∈ Γ` in `Ω⁻`. -/
theorem proposition_5_outer_holder (D : SmoothDomain (n + 1 + n + 1)) (hn : 1 ≤ n) {k : ℝ}
    (hk : k ≠ 0) {L ν : NNReal} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸} (h : IsHolderPair D L ν g₁ g₂)
    {ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))} (hξ : ξ ∈ D.boundary) :
    TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).1) (nhdsWithin (𝔢 ξ) (domainOuter D))
        (helmCauchyMinusOut n D k g₁ g₂ ξ).1 ∧
      TendstoC (fun Y => (helmMatrixCauchyOut n D k g₁ g₂ Y).2)
        (nhdsWithin (𝔢 ξ) (domainOuter D)) (helmCauchyMinusOut n D k g₁ g₂ ξ).2 :=
  tendstoC_helmMatrixCauchyOut_domainOuter hn hk hν hν1 h hξ

/-- **[ABBDeSS12b, §4, p. 13], the jump**: `P⁺_K[G₁₂] − P⁻_K[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂`. -/
theorem section_4_jump_holder (D : SmoothDomain (n + 1 + n + 1)) (k : ℝ)
    (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸)
    (ξ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    helmCauchyPlusOut n D k g₁ g₂ ξ - helmCauchyMinusOut n D k g₁ g₂ ξ =
      (hermConst n • g₁ ξ, hermConst n • g₂ ξ) :=
  helmCauchyPlusOut_sub_helmCauchyMinusOut g₁ g₂ ξ

/-- **[ABBDeSS12b, §5, the exterior class of (11)]: the exterior Cauchy integrals are radiating**:
for data continuous on `∂Γ`, `C^K_Γ[G₁₂]` satisfies the radiation condition
(`IsHelmRadiating`: `G₁₂ = O(|X|^{−(2n−1)/2})`, `(1 + iX̂)(g₁ − g₂)` and `(1 + iX̂|)(g₁ + g₂)`
`o(|X|^{−(2n−1)/2})`), any smooth domain, `k ≠ 0`. -/
theorem section_5_cauchy_radiating {k : ℝ} (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1))
    {S : Set 𝔼} {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : CCont S g₁) (hg₂ : CCont S g₂)
    (hS : ∀ ζ ∈ D.boundary, 𝔢 ζ ∈ S) :
    IsHelmRadiating n
      (fun Y => (helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y).1)
      (fun Y => (helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y).2) :=
  isHelmRadiating_helmMatrixCauchyOut hk D hg₁ hg₂ hS

/-- **[ABBDeSS12b, §5, (13) and the uniqueness in Theorem 8]: the Cauchy formula in `Ω⁻`**: for
`G₁₂` of class `C¹` and Helmholtz H-monogenic in `Ω⁻`, radiating, with a continuous extension
`Ḡ₁₂` to `closure Ω⁻`, `C^K_Γ[Ḡ₁₂] = −(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω⁻` and `0` in `Ω⁺`, any
smooth domain, `k ≠ 0` (Sommerfeld's argument). -/
theorem section_5_exterior_cauchy {k : ℝ} (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1))
    {g₁ g₂ G₁ G₂ : 𝔼 → 𝔸} (hs₁ : PartsContDiffOn g₁ (domainOuter D))
    (hs₂ : PartsContDiffOn g₂ (domainOuter D))
    (hmon : ∀ x ∈ domainOuter D, IsHelmholtzHMonogenicAt k g₁ g₂ x)
    (hc₁ : CCont (closure (domainOuter D)) G₁) (hc₂ : CCont (closure (domainOuter D)) G₂)
    (he₁ : ∀ x ∈ domainOuter D, G₁ x = g₁ x) (he₂ : ∀ x ∈ domainOuter D, G₂ x = g₂ x)
    (hrad : IsHelmRadiating n g₁ g₂) :
    (∀ Y ∈ domainOuter D, helmMatrixCauchyOut n D k (fun ζ => G₁ (𝔢 ζ)) (fun ζ => G₂ (𝔢 ζ)) Y =
      -(hermConst n • g₁ Y, hermConst n • g₂ Y)) ∧
    ∀ Y ∈ domainInner D,
      helmMatrixCauchyOut n D k (fun ζ => G₁ (𝔢 ζ)) (fun ζ => G₂ (𝔢 ζ)) Y = 0 :=
  helmMatrixCauchyOut_eq_of_radiating hk D hs₁ hs₂ hmon hc₁ hc₂ he₁ he₂ hrad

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
`0` in `Ω⁻`, for `G₁₂ ∈ C¹(Ω̄)`, a field of the calculus (for smooth functions: `proposition_3`). -/
theorem proposition_3_calculus (u : Vp) (hu : u ∈ S.dom) :
    S.Dp (S.Tp u) = S.c • u ∧ S.Dm (S.Tm u) = 0 :=
  ⟨S.Dp_Tp u hu, S.Dm_Tm u hu⟩

/-- **[ABBDeSS12b, Proposition 5], p. 12 (Plemelj–Sokhotski)**:
`lim_{Y → U, Y ∈ Ω^±} C^K_Γ[G₁₂](Y) = c(±½G₁₂(U) + ½H^K_Γ[G₁₂](U))`. -/
theorem proposition_5 (g : B) :
    S.bvp (S.Cp g) = S.c • ((1 / 2 : ℂ) • g + (1 / 2 : ℂ) • S.hilbert g) ∧
      S.bvm (S.Cm g) = S.c • (-(1 / 2 : ℂ) • g + (1 / 2 : ℂ) • S.hilbert g) :=
  ⟨S.pPlus_eq g, S.pMinus_eq g⟩

/-- **[ABBDeSS12b, §4], p. 13**: `P^±_K` and the traces of `HM^𝒦(Ω^±)`: `P⁺_K − P⁻_K = c`,
`(P⁺_K)² = cP⁺_K`, `(P⁻_K)² = −cP⁻_K`, `P^±_K P^∓_K = 0`, `P⁺_K` (`P⁻_K`) is `c` (`−c`) on the
traces of the null solutions in `Ω⁺` (`Ω⁻`) and `0` on those in `Ω⁻` (`Ω⁺`), null solutions
continuous up to `Γ` (in `Ω⁻` under the radiation condition). -/
theorem section_4_projections (g : B) :
    S.pPlus g - S.pMinus g = S.c • g ∧ S.pPlus (S.pPlus g) = S.c • S.pPlus g ∧
      S.pMinus (S.pMinus g) = -(S.c • S.pMinus g) ∧ S.pPlus (S.pMinus g) = 0 ∧
      S.pMinus (S.pPlus g) = 0 ∧
      (∀ u ∈ S.domp, S.Dp u = 0 → S.pPlus (S.bvp u) = S.c • S.bvp u ∧ S.pMinus (S.bvp u) = 0) ∧
      ∀ v ∈ S.domm, S.Dm v = 0 → S.pMinus (S.bvm v) = -(S.c • S.bvm v) ∧ S.pPlus (S.bvm v) = 0 :=
  ⟨S.pPlus_sub_pMinus g, S.pPlus_pPlus g, S.pMinus_pMinus g, S.pPlus_pMinus g, S.pMinus_pPlus g,
    fun _ hm hu => ⟨S.pPlus_bvp hm hu, S.pMinus_bvp hm hu⟩,
    fun _ hm hv => ⟨S.pMinus_bvm hm hv, S.pPlus_bvm hm hv⟩⟩

/-- **[ABBDeSS12b, Theorem 5], p. 13**: `H^K_Γ` is bounded on `C^{0,ν}(Γ)` and an involution. -/
theorem theorem_5 :
    (∃ C : ℝ, ∀ g, ‖S.hilbert g‖ ≤ C * ‖g‖) ∧ ∀ g, S.hilbert (S.hilbert g) = g :=
  ⟨S.exists_norm_hilbert_le, S.hilbert_hilbert⟩

/-- **[ABBDeSS12b, Corollary 2, (10)], p. 13**: `‖P⁻_K[G₁₂]‖_{ν,Γ} ≤ c_Γ ‖G₁₂‖_{ν,Γ}`. -/
theorem corollary_2 : ∃ C : ℝ, ∀ g, ‖S.pMinus g‖ ≤ C * ‖g‖ := S.exists_norm_pMinus_le

/-- **[ABBDeSS12b, Theorem 7], p. 14**: for `F₁₂ ∈ HM^𝒦(Ω)` and `G₁₂ ∈ C¹(Ω̄)`,
`J₁₂ = T^K G₁₂ + F₁₂` solves `ΔJ₁₂ + k²J₁₂ = 0` iff `((𝒟_{(Z,Z†)})† + 𝒦†)G₁₂ = O`. -/
theorem theorem_7 {F : Vp} (hF : S.Dp F = 0) (G : Vp) (hG : G ∈ S.dom) :
    S.Lp (S.Tp G + F) = 0 ↔ S.Ddp G = 0 :=
  S.helmholtz_eq_zero_iff hF G hG

/-- **[ABBDeSS12b, (11)], p. 14**: the Riemann (transmission) problem `Φ ∈ HM^𝒦(Ω^±)`,
continuous up to `Γ` from both sides (in `Ω⁻` under the radiation condition),
`[Φ]⁺ = G[Φ]⁻ + F` on `Γ`. -/
theorem equation_11 (G F : B) (Φp : Vp) (Φm : Vm) :
    S.IsRiemannSolution G F Φp Φm ↔
      Φp ∈ S.domp ∧ Φm ∈ S.domm ∧ S.Dp Φp = 0 ∧ S.Dm Φm = 0 ∧ S.bvp Φp = G * S.bvm Φm + F :=
  Iff.rfl

/-- **[ABBDeSS12b, Theorem 8], p. 14**: for a constant invertible `G`, (11) has a unique solution,
`Φ = c⁻¹ X C^K_Γ[G⁻¹F]` with `X = G` in `Ω⁺`, `X = 𝟏₀` in `Ω⁻`. -/
theorem theorem_8 (G : Aˣ) (F : B) :
    S.IsRiemannSolution (algebraMap A B G) F (S.c⁻¹ • ((G : A) • S.Cp (((G⁻¹ : Aˣ) : A) • F)))
        (S.c⁻¹ • S.Cm (((G⁻¹ : Aˣ) : A) • F)) ∧
      ∃! p : Vp × Vm, S.IsRiemannSolution (algebraMap A B G) F p.1 p.2 :=
  ⟨S.riemann_const G F, S.existsUnique_riemann_const G F⟩

/-- **[ABBDeSS12b, (13)–(14)], p. 15**: `Φ = C^K_Γ[φ]` solves (11) iff
`P⁺_K[φ] = G P⁻_K[φ] + F`; every solution, continuous up to `Γ` from both sides, is of the form
(13), with `φ = c⁻¹([Φ]⁺ − [Φ]⁻)`. -/
theorem equation_13_14 (G F φ : B) {Φp : Vp} {Φm : Vm} (hpm : Φp ∈ S.domp) (hmm : Φm ∈ S.domm)
    (hp : S.Dp Φp = 0) (hm : S.Dm Φm = 0) :
    (S.IsRiemannSolution G F (S.Cp φ) (S.Cm φ) ↔ S.pPlus φ = G * S.pMinus φ + F) ∧
      S.Cp (S.c⁻¹ • (S.bvp Φp - S.bvm Φm)) = Φp ∧ S.Cm (S.c⁻¹ • (S.bvp Φp - S.bvm Φm)) = Φm :=
  ⟨S.riemann_cauchy_iff G F φ, S.eq_cauchy hpm hmm hp hm⟩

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

/-! ## §§4–5 on the unit ball -/

section Ball

variable {n : ℕ} {k : ℝ} {ν : NNReal}

local notation "𝔹" => unitBallDomain (n + 1 + n + 1)

/-- **[ABBDeSS12b, Proposition 2], p. 11, on the unit ball**: for `G₁₂ ∈ C¹(B̄)` smooth in `B` with
`𝒟^𝒦 G₁₂ = 0`, `C^K_Γ[[G₁₂]⁺] = cG₁₂` in `B` and `0` outside `B̄` (`n ≥ 2`, `k ≠ 0`, `0 < ν < 1`). -/
theorem proposition_2_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) {u : smoothMatFun (domainInner 𝔹)} (hu : u ∈ ballDom n)
    (hD : matDiracK (isOpen_domainInner 𝔹) k u = 0) :
    ballCp k ν hn hk hν (ballBV ν isBallSide_inner u) = hermConst n • u ∧
      ballCm k ν hn hk hν (ballBV ν isBallSide_inner u) = 0 :=
  (ballRiemannCalculus hn hk hν hν1).cauchy_of_dom hu hD

/-- **[ABBDeSS12b, Proposition 5], p. 12, on the unit ball**: the boundary values of `C^K_Γ[G₁₂]`,
`G₁₂ ∈ C^{0,ν}(S)`, are `c(±½G₁₂ + ½H^K_Γ G₁₂)`, `H^K_Γ = H_Γ + (2/c)W` on `C^{0,ν}(S)`. -/
theorem proposition_5_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) (g : SphereHolder n ν) :
    ballBV ν isBallSide_inner (ballCp k ν hn hk hν g) = hermConst n • ((1 / 2 : ℂ) • g +
        (1 / 2 : ℂ) • (sphereHolderHilbert hν hν1 + (2 / hermConst n) • sphereHolderW k hn hk hν hν1 :
          SphereHolder n ν →L[ℂ] SphereHolder n ν) g) ∧
      ballBV ν isBallSide_outer (ballCm k ν hn hk hν g) = hermConst n • (-(1 / 2 : ℂ) • g +
        (1 / 2 : ℂ) • (sphereHolderHilbert hν hν1 + (2 / hermConst n) • sphereHolderW k hn hk hν hν1 :
          SphereHolder n ν →L[ℂ] SphereHolder n ν) g) :=
  proposition_5 (ballRiemannCalculus hn hk hν hν1) g

/-- **[ABBDeSS12b, Theorem 5], p. 13, on the unit ball**: `H^K_Γ = H_Γ + (2/c)W` is bounded on
`C^{0,ν}(S)` and an involution. -/
theorem theorem_5_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) :
    (∃ C : ℝ, ∀ g, ‖(sphereHolderHilbert hν hν1 + (2 / hermConst n) • sphereHolderW k hn hk hν hν1 :
          SphereHolder n ν →L[ℂ] SphereHolder n ν) g‖ ≤ C * ‖g‖) ∧
      ∀ g, (sphereHolderHilbert hν hν1 + (2 / hermConst n) • sphereHolderW k hn hk hν hν1 :
          SphereHolder n ν →L[ℂ] SphereHolder n ν)
        ((sphereHolderHilbert hν hν1 + (2 / hermConst n) • sphereHolderW k hn hk hν hν1 :
          SphereHolder n ν →L[ℂ] SphereHolder n ν) g) = g :=
  theorem_5 (ballRiemannCalculus hn hk hν hν1)

/-- **[ABBDeSS12b, Corollary 2, (10)], p. 13, on the unit ball**:
`‖P⁻_K[G₁₂]‖_{ν,S} ≤ c_S ‖G₁₂‖_{ν,S}`. -/
theorem corollary_2_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ C : ℝ, ∀ g : SphereHolder n ν,
      ‖ballBV ν isBallSide_outer (ballCm k ν hn hk hν g)‖ ≤ C * ‖g‖ :=
  corollary_2 (ballRiemannCalculus hn hk hν hν1)

/-- **[ABBDeSS12b, Theorem 7], p. 14, on the unit ball**: for `F₁₂` smooth in `B` with
`𝒟^𝒦 F₁₂ = 0` and `G₁₂ ∈ C¹(B̄)`, `(Δ + k²)(T^K G₁₂ + F₁₂) = 0` in `B` iff `(𝒟^𝒦)†G₁₂ = 0`. -/
theorem theorem_7_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) {F : smoothMatFun (domainInner 𝔹)}
    (hF : matDiracK (isOpen_domainInner 𝔹) k F = 0) (G : smoothMatFun (domainInner 𝔹))
    (hG : G ∈ ballDom n) :
    matHelmholtz (isOpen_domainInner 𝔹) k (ballTp n k hk G + F) = 0 ↔
      matDiracKDagger (isOpen_domainInner 𝔹) k G = 0 :=
  theorem_7 (ballRiemannCalculus hn hk hν hν1) hF G hG

/-- **[ABBDeSS12b, Theorem 8], p. 14, on the unit ball**: for a constant invertible circulant `G`,
the Riemann problem (11) has the unique solution `c⁻¹ X C^K_Γ[G⁻¹F]`, unique among all null
solutions of `𝒟^𝒦` in `B` and outside `B̄` with boundary values in `C^{0,ν}(S)` from both sides
that are radiating outside `B̄` (`radiatingSubmodule`). -/
theorem theorem_8_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) (G : (ℂ × ℂ)ˣ) (F : SphereHolder n ν) :
    ∃! p : smoothMatFun (domainInner 𝔹) × smoothMatFun (domainOuter 𝔹),
      (ballRiemannCalculus hn hk hν hν1).IsRiemannSolution (algebraMap (ℂ × ℂ) (SphereHolder n ν) G) F p.1 p.2 :=
  (theorem_8 (ballRiemannCalculus hn hk hν hν1) G F).2

/-- **[ABBDeSS12b, Theorem 9], p. 15, on the unit ball**: if `c_S` bounds `P⁻_K` on `C^{0,ν}(S)`
and `c_S ‖G − 1‖ < 1`, the Riemann problem (11) has a unique solution among all null solutions of
`𝒟^𝒦` in `B` and outside `B̄` with boundary values in `C^{0,ν}(S)` from both sides that are
radiating outside `B̄`. -/
theorem theorem_9_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν) (hν1 : ν < 1) (G F : SphereHolder n ν) {cΓ : ℝ}
    (hcΓ : ∀ g, ‖ballBV ν isBallSide_outer (ballCm k ν hn hk hν g)‖ ≤ cΓ * ‖g‖)
    (h : cΓ * ‖G - 1‖ < 1) :
    ∃! p : smoothMatFun (domainInner 𝔹) × smoothMatFun (domainOuter 𝔹),
      (ballRiemannCalculus hn hk hν hν1).IsRiemannSolution G F p.1 p.2 :=
  theorem_9 (ballRiemannCalculus hn hk hν hν1) G F hcΓ h

/-- **[ABBDeSS12b, §5, (13) and the uniqueness in Theorem 8], on the unit ball**: a radiating null
solution `G₁₂` of `𝒟^𝒦` smooth outside `B̄` with a boundary value `[G₁₂]⁻ ∈ C^{0,ν}(S)` is
`−c⁻¹C^K_Γ[[G₁₂]⁻]` outside `B̄`, and `C^K_Γ[[G₁₂]⁻] = 0` in `B` (`n ≥ 2`, `k ≠ 0`, `0 < ν`). -/
theorem section_5_exterior_cauchy_ball (hn : 1 ≤ n) (hk : k ≠ 0) (hν : 0 < ν)
    {u : smoothMatFun (domainOuter 𝔹)} (hu : u ∈ traceSubmodule (domainOuter 𝔹) ν)
    (hrad : u ∈ radiatingSubmodule n (domainOuter 𝔹))
    (hD : matDiracK (isOpen_domainOuter 𝔹) k u = 0) :
    ballCp k ν hn hk hν (ballBV ν isBallSide_outer u) = 0 ∧
      ballCm k ν hn hk hν (ballBV ν isBallSide_outer u) = -(hermConst n • u) :=
  ballCauchy_minus_of_radiating hn hk hν hu hrad hD

end Ball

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

/-- **[ABBDeSS12b, §4], p. 9, as printed fails for `n = 1`**: "`θ(X)` denotes the fundamental
solution of the Laplacian, which itself behaves as `O(|X|^{−2n+2})` when `|X| → 0`"; in `ℝ²` the
fundamental solution `θ = ln|X|/(2π)` (`⟨θ, Δφ⟩ = φ(0)`) is not `O(|X|^{−2n+2}) = O(1)` at the
origin: it is unbounded on every punctured neighbourhood of `0` (`not_isBigO_log_norm_div_one`). -/
theorem section_4_theta_printed :
    (∀ φ : 𝓢(EuclideanSpace ℝ (Fin (1 + 1)), ℂ),
      ∫ x, Complex.log ‖x‖ / (2 * Real.pi) * (Δ φ) x = φ 0) ∧
    ¬ (fun x : EuclideanSpace ℝ (Fin (1 + 1)) => Real.log ‖x‖ / (2 * Real.pi)) =O[𝓝[≠] 0]
      fun x => ‖x‖ ^ (-2 * (1 : ℤ) + 2) :=
  ⟨integral_log_norm_div_mul_laplacian (by simp), by
    simpa using not_isBigO_log_norm_div_one (V := EuclideanSpace ℝ (Fin (1 + 1)))⟩

end Errata

end CliffordAnalysis.ABBDeSS12b
