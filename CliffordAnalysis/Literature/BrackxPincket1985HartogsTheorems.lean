/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularBounded
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularExtension
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularHartogs

/-!
# [BP84]: Two Hartogs theorems for nullsolutions of overdetermined systems in Euclidean space

F. Brackx and W. Pincket, "Two Hartogs theorems for nullsolutions of overdetermined systems in
Euclidean space," *Complex Variables: Theory and Application* 4(3), 205–222, 1985
(doi:10.1080/17476938508814106; volume 4, not the 5 of [BPst]'s reference list); read from the
typescript, pp. 5–24.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting: `A = Cl_{0,n}` (`EuclideanCliffordAlgebra n`) with
`|·|₀` read through the coordinates (`euclideanCliffordCoordinateEquiv`);
`D_x = ∑_{i=0}^m eᵢ ∂_{xᵢ}` and `D_y = ∑_{j=0}^k e_j ∂_{y_j}`, `e₀ = 1`, acting on the left
(`ckPointDirac`) and on the right (`ckPointRightDirac`); `E(x) = x̄/(ω_{m+1} |x|^{m+1})`
(`ckFundamentalSolution`); biregular functions are `IsCKBiregular`.

Where the formal statement departs from the paper:

* `m = k = n`: both variables range over `ℝ^{n+1}` and both operators use all of `e₁, …, eₙ`;
* the manifolds-with-boundary `S_x`, `S_y` of Theorem 2.6 are closed balls, and the double integral
  over `∂S_x × ∂S_y` is the iterated integral (2.1) from which the paper obtains it; Corollary 2.7
  is stated with the iterated integral over `B(a, R) × B(b, R)`;
* in Lemma 2.1 normal convergence is a summable bound `M_r` of `|f_r|₀` on `G_x` (and `N_s` on
  `G_y`), and the conclusion a summable bound of the product terms on `G_x × G_y`;
* in Theorem 2.12 the conclusion is the biregularity of the limit and the uniform convergence on
  compact sets of the sequence itself; the convergence of all the derivatives
  (`theorem_2_12_derivatives`) is stated for `n ≥ 1`;
* in Theorem 2.4 "real-analytic" is `AnalyticOnNhd ℝ` of the coordinates `𝔈 f`; the theorem holds
  for every `n`, `n = 0` separately (a biregular function is then locally constant).  The paper
  proves it from Siciak's theorem (Lemma 2.3); here it is proved after Boman, by local boundedness
  and Theorem 2.2 (`FunctionTheory/CK/CKBiregularHartogs.lean`);
* Corollary 2.5 is stated for `n ≥ 1`, which the harmonicity of the slices uses.  It, the
  derivatives of Theorem 2.12, the example of 3.2 and Theorem 3.3 use the joint regularity of a
  biregular function; it comes from Theorem 2.4 through the local bound it gives
  (`locallyBounded_of_isCKBiregular`) and Theorem 2.2, so none of them assumes a bound;
* in Lemma 3.1, `F(x) = −(1/ω_{m+1}) ∫ (u − x)‾/|u − x|^{m+1} φ(u) du` is the Newtonian potential
  `E ∗ φ` of [BP82] (`ckNewtonianPotential 0`), and `φ ∈ D^p` is `C^p` with compact support;
* in Theorem 2.8 and Corollaries 2.9–2.10 `n ≥ 1`, as in Proposition 2.11; in Theorem 2.2 `n ≥ 1`
  too, which the harmonicity of the slices uses, and "locally bounded" is a bound of `|f|₀` on each
  compact subset of `Ω`;
* in Lemma 3.2 `n ≥ 1`, which the identity theorem for the support of `f` uses, and `D^p` is `C^p`
  with compact support;
* Theorem 3.3 and the example of 3.2 are stated for `n ≥ 1`, which Lemma 3.2 uses.  Theorem 2.4
  makes `f` of class `C^∞`, which the paper's proof needs: its `α = −(D_x φ) f` and
  `β = −f (φ D_y)` are to lie in `D^∞`;
* in Theorem 3.3 the uniqueness is proved by the identity theorem on the slices
  `{x : (x, y) ∈ Ω}`, not, as in the paper, by the uniqueness in Lemma 3.2.  The existence is the paper's argument, the component `Γ` of the far
  points being taken in the complement of `K` rather than of `supp φ`;
* the example of 3.2 is proved from Theorem 3.3 with `K = {|(x, y)| ≤ 1/2}`, the shell being
  connected in `ℝ^{2n+2}`; the paper's own argument (p. 18) extends `f` by Cauchy's integral in
  `x` over `|u| = 3/4` and analytic continuation;
* not stated: Lemma
  2.3 (Siciak's theorem of several complex variables, which the paper cites), Definitions
  3.1–3.3, the Remark after Theorem 3.3 and the examples of 3.6–3.7, which live in `ℝ² × ℝ²` and in
  cylinders with `m, k < n`.

Each declaration's docstring gives the page. This file is [BP84]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BP84

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BP84, Definition 1.1], p. 8**: `f : Ω → A` is biregular in `Ω` iff for each `y`,
`f ∈ C¹(U_y; A)`, for each `x`, `f ∈ C¹(V_x; A)`, and `D_x f = 0` in `U_y`, `f D_y = 0` in `V_x`. -/
theorem definition_1_1 (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    IsCKBiregular Ω f ↔
      (∀ y, ContDiffOn ℝ 1 (fun x => 𝔈 n (f (x, y))) {x | (x, y) ∈ Ω}) ∧
      (∀ x, ContDiffOn ℝ 1 (fun y => 𝔈 n (f (x, y))) {y | (x, y) ∈ Ω}) ∧
      (∀ p ∈ Ω, ckPointDirac (fun x => f (x, p.2)) p.1 = 0) ∧
      (∀ p ∈ Ω, ckPointRightDirac (fun y => f (p.1, y)) p.2 = 0) :=
  Iff.rfl

/-- **[BP84, Lemma 2.1], p. 9**: let `∑ f_r(x)` and `∑ g_s(y)` be two series of `A`-valued
functions converging normally in `G_x` and `G_y`; then the product series is normally convergent
in `G_x × G_y`. -/
theorem lemma_2_1 {X Y : Type*} {f : ℕ → X → EuclideanCliffordAlgebra n}
    {g : ℕ → Y → EuclideanCliffordAlgebra n} {Gx : Set X} {Gy : Set Y} {M N : ℕ → ℝ}
    (hf : ∀ r, ∀ x ∈ Gx, ‖𝔈 n (f r x)‖ ≤ M r) (hg : ∀ s, ∀ y ∈ Gy, ‖𝔈 n (g s y)‖ ≤ N s)
    (hM : Summable M) (hN : Summable N) :
    ∃ L : ℕ × ℕ → ℝ, Summable L ∧
      ∀ p : ℕ × ℕ, ∀ x ∈ Gx, ∀ y ∈ Gy, ‖𝔈 n (f p.1 x * g p.2 y)‖ ≤ L p :=
  exists_summable_norm_mul_le hf hg hM hN

/-- **[BP84, Theorem 2.2], p. 9** (the weak Hartogs theorem): if `f` is biregular and locally
bounded in `Ω`, then `f` is real-analytic in `Ω`. -/
theorem theorem_2_2 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    AnalyticOnNhd ℝ (fun p => 𝔈 n (f p)) Ω :=
  analyticOnNhd_of_isCKBiregular_of_locallyBounded hn hΩ hf hb

/-- **[BP84, Theorem 2.4], p. 12** (the Hartogs theorem): if `f` is biregular in `Ω`, then `f` is
real-analytic in `Ω`. -/
theorem theorem_2_4 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) : AnalyticOnNhd ℝ (fun p => 𝔈 n (f p)) Ω :=
  analyticOnNhd_of_isCKBiregular hΩ hf

/-- **[BP84, Corollary 2.5], p. 12**: if `f` is biregular in `Ω`, then `f` is harmonic in `Ω`. -/
theorem corollary_2_5 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    ContDiffOn ℝ ∞ (fun p => 𝔈 n (f p)) Ω ∧ ∀ p ∈ Ω,
      ∑ i : Fin (n + 1), (iteratedFDeriv ℝ 2 (fun p => 𝔈 n (f p)) p
          ![(Pi.single i 1, 0), (Pi.single i 1, 0)] +
        iteratedFDeriv ℝ 2 (fun p => 𝔈 n (f p)) p ![(0, Pi.single i 1), (0, Pi.single i 1)]) =
        0 :=
  harmonic_of_isCKBiregular_of_locallyBounded hn hΩ hf
    (locallyBounded_of_isCKBiregular hn hΩ hf)

/-- **[BP84, Theorem 2.6], p. 13** (Cauchy's integral formula), on balls, in the iterated form
(2.1): if `f` is biregular in `Ω ⊇ B̄(a, R₁) × B̄(b, R₂)`, then for `(x, y) ∈ B(a, R₁) × B(b, R₂)`,
`f(x, y) = ∫_{∂B(b,R₂)} (∫_{∂B(a,R₁)} E(u − x) dσ_u f(u, v)) dσ_v E(v − y)`. -/
theorem theorem_2_6 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {a b x y : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (hsub : euclideanClosedBall a R₁ ×ˢ euclideanClosedBall b R₂ ⊆ Ω)
    (hx : x ∈ euclideanBall a R₁) (hy : y ∈ euclideanBall b R₂) :
    𝔈 n (f (x, y)) = ckBallFlux b R₂
      (fun v => (𝔈 n).symm (ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x))
        (fun u => f (u, v))))
      (fun v => ckFundamentalSolution n (v - y)) :=
  ckCoords_eq_ckBallFlux_ckBallFlux hΩ hf hsub hx hy

/-- **[BP84, Corollary 2.7], p. 13** (mean value theorem): if `f` is biregular in `Ω` and
`B̄(a, R) × B̄(b, R) ⊆ Ω`, then
`f(a, b) = (1/(V_{m+1} V_{k+1} R^{m+k+2})) ∫_{B(a,R) × B(b,R)} f(u, v) du dv`. -/
theorem corollary_2_7 {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {a b : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : euclideanClosedBall a R ×ˢ euclideanClosedBall b R ⊆ Ω) :
    𝔈 n (f (a, b)) = (volume.real (euclideanBall b R))⁻¹ • ∫ v in euclideanBall b R,
      (volume.real (euclideanBall a R))⁻¹ • ∫ u in euclideanBall a R, 𝔈 n (f (u, v)) :=
  ckCoords_eq_volume_inv_smul_integral_integral hΩ hf hR hsub

/-- **[BP84, Theorem 2.8], p. 13** (maximum modulus theorem): let `f` be biregular in the open,
connected `Ω`; if there is `(a, b) ∈ Ω` with `|f(x, y)|₀ ≤ |f(a, b)|₀` for all `(x, y) ∈ Ω`, then
`f` is constant in `Ω`. -/
theorem theorem_2_8 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hq : q ∈ Ω)
    (hmax : ∀ p ∈ Ω, ‖CliffordSelf.ofCl (f p)‖ ≤ ‖CliffordSelf.ofCl (f q)‖) :
    ∀ p ∈ Ω, f p = f q :=
  eq_of_isCKBiregular_of_forall_norm_le hn hΩ hc.isPreconnected hf hq hmax

/-- **[BP84, Corollary 2.9], p. 14**: if `f` is biregular in the open and bounded `Ω` and
continuous on `Ω̄`, then `sup_Ω̄ |f|₀ = sup_{∂Ω} |f|₀`. -/
theorem corollary_2_9 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (hcont : ContinuousOn (fun p => 𝔈 n (f p)) (closure Ω)) :
    ∀ p ∈ closure Ω, ∃ q ∈ frontier Ω, ‖CliffordSelf.ofCl (f p)‖ ≤ ‖CliffordSelf.ofCl (f q)‖ :=
  exists_frontier_norm_le_of_isCKBiregular hn hΩ hb hf hcont

/-- **[BP84, Corollary 2.10], p. 14**: let `Ω_x`, `Ω_y` be open and bounded; if `f` is biregular in
`Ω = Ω_x × Ω_y` and continuous on `Ω̄`, then `sup_Ω̄ |f|₀ = sup_{∂Ω_x × ∂Ω_y} |f|₀`. -/
theorem corollary_2_10 (hn : 1 ≤ n) {Ωx Ωy : Set (EuclideanPoint (n + 1))} (hx : IsOpen Ωx)
    (hy : IsOpen Ωy) (hbx : Bornology.IsBounded Ωx) (hby : Bornology.IsBounded Ωy)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular (Ωx ×ˢ Ωy) f)
    (hcont : ContinuousOn (fun p => 𝔈 n (f p)) (closure (Ωx ×ˢ Ωy))) :
    ∀ p ∈ closure (Ωx ×ˢ Ωy), ∃ q ∈ frontier Ωx ×ˢ frontier Ωy,
      ‖CliffordSelf.ofCl (f p)‖ ≤ ‖CliffordSelf.ofCl (f q)‖ :=
  exists_frontier_prod_norm_le_of_isCKBiregular hn hx hy hbx hby hf hcont

/-- **[BP84, Proposition 2.11], p. 15** (Liouville's theorem): if `f` is biregular and bounded in
the whole of `ℝ^{m+1} × ℝ^{k+1}`, then `f` must be a constant. -/
theorem proposition_2_11 (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular univ f) {M : ℝ} (hM : ∀ p, ‖𝔈 n (f p)‖ ≤ M) (p q) : f p = f q :=
  eq_const_of_isCKBiregular_univ hn hf hM p q

/-- **[BP84, Theorem 2.12], p. 15** (Weierstrass): let `(f_s)` be a sequence of biregular
functions in `Ω`, uniformly Cauchy on each compact `K ⊆ Ω`; then there exists a biregular function
`f` in `Ω` to which it converges uniformly on the compact subsets of `Ω`. -/
theorem theorem_2_12 (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ s, IsCKBiregular Ω (F s))
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun s p => 𝔈 n (F s p)) atTop K) :
    ∃ f, IsCKBiregular Ω f ∧
      TendstoLocallyUniformlyOn (fun s p => 𝔈 n (F s p)) (fun p => 𝔈 n (f p)) atTop Ω :=
  exists_isCKBiregular_tendstoLocallyUniformlyOn hn hΩ hF hC

/-- **[BP84, Theorem 2.12], p. 16**, the derivatives: under the hypotheses of the theorem, the
limit `f` is of class `C^∞` and the sequences `(∂_x^α ∂_y^β f_s)` converge uniformly on the compact
subsets of `Ω` to `∂_x^α ∂_y^β f`. -/
theorem theorem_2_12_derivatives (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ s, IsCKBiregular Ω (F s))
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hlim : TendstoLocallyUniformlyOn (fun s p => 𝔈 n (F s p)) (fun p => 𝔈 n (f p)) atTop Ω)
    (i : ℕ) :
    ContDiffOn ℝ ∞ (fun p => 𝔈 n (f p)) Ω ∧
      TendstoLocallyUniformlyOn (fun s => iteratedFDeriv ℝ i (fun p => 𝔈 n (F s p)))
        (iteratedFDeriv ℝ i (fun p => 𝔈 n (f p))) atTop Ω :=
  tendstoLocallyUniformlyOn_iteratedFDeriv_of_isCKBiregular hn hΩ hF
    (fun s => locallyBounded_of_isCKBiregular hn hΩ (hF s)) hlim i

/-- **[BP84, Lemma 3.1], p. 19**: for `φ ∈ D^p(ℝ^{m+1}; A)`, `p ≥ 1`, the function
`F(x) = −(1/ω_{m+1}) ∫ (u − x)‾/|u − x|^{m+1} φ(u) du^{m+1}` is of class `C^p` in `ℝ^{m+1}` and
satisfies `DF = φ` in `ℝ^{m+1}`. -/
theorem lemma_3_1 {p : ℕ∞} (hp : 1 ≤ p) {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ p (fun y => 𝔈 n (φ y))) (hφc : HasCompactSupport φ) :
    ContDiff ℝ p (fun x => 𝔈 n (ckNewtonianPotential 0 φ x)) ∧
      ckPointDirac (ckNewtonianPotential 0 φ) = φ :=
  ⟨contDiff_ckNewtonianPotential_zero hφ hφc, ckPointDirac_ckNewtonianPotential_zero hp hφ hφc⟩

/-- **[BP84, Lemma 3.2], p. 19**: let `φ, ψ ∈ D^p(ℝ^{m+1} × ℝ^{k+1}; A)`, `p ≥ 1`, with
`φ D_y = D_x ψ`; then there exists a unique `f ∈ D^p(ℝ^{m+1} × ℝ^{k+1}; A)` with `D_x f = φ` and
`f D_y = ψ`. -/
theorem lemma_3_2 (hn : 1 ≤ n) {p : ℕ∞} (hp : 1 ≤ p)
    {φ ψ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ p (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ p (fun q => 𝔈 n (ψ q))) (hψc : HasCompactSupport ψ)
    (hc : ∀ x y, ckPointRightDirac (fun y => φ (x, y)) y = ckPointDirac (fun x => ψ (x, y)) x) :
    ∃! f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (ContDiff ℝ p (fun q => 𝔈 n (f q)) ∧ HasCompactSupport f) ∧
      (∀ x y, ckPointDirac (fun x => f (x, y)) x = φ (x, y)) ∧
      ∀ x y, ckPointRightDirac (fun y => f (x, y)) y = ψ (x, y) :=
  existsUnique_ckPointDirac_ckPointRightDirac hn hp hφ hφc hψ hψc hc

/-- **[BP84, 3.2], p. 18**: `Ω = {(x, y) : 1/2 < |(x, y)| < 1}` is not a domain of
biregularity: every biregular function in `Ω` extends to a biregular function in the unit ball. -/
theorem section_3_2 (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular {p | 1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
      √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} f) :
    ∃ g, IsCKBiregular {p | √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} g ∧
      EqOn g f {p | 1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
        √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} :=
  exists_isCKBiregular_ball_eqOn_shell hn hf
    (locallyBounded_of_isCKBiregular hn isOpen_ckShell_setOf hf)

/-- **[BP84, Theorem 3.3], p. 20** (Hartogs): let `Ω` be open in `ℝ^{m+1} × ℝ^{k+1}` and `K ⊆ Ω`
compact with `Ω ∖ K` connected; then each biregular function in `Ω ∖ K` may be uniquely extended
to a biregular function in `Ω`. -/
theorem theorem_3_3 (hn : 1 ≤ n) {Ω K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hc : IsConnected (Ω \ K))
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular (Ω \ K) f) :
    ∃ g, IsCKBiregular Ω g ∧ EqOn g f (Ω \ K) ∧
      ∀ g', IsCKBiregular Ω g' → EqOn g' f (Ω \ K) → EqOn g' g Ω :=
  exists_isCKBiregular_eqOn_diff_unique hn hΩ hK hKΩ hc.isPreconnected hf
    (locallyBounded_of_isCKBiregular hn (hΩ.sdiff hK.isClosed) hf)

end CliffordAnalysis.BP84
