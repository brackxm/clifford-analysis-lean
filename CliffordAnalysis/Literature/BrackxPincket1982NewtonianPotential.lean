/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialHolder
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicWeakRegularity

/-!
# [BP82]: The Newtonian potential for a generalized Cauchy–Riemann operator in Euclidean space

F. Brackx and W. Pincket, "The Newtonian potential for a generalized Cauchy–Riemann operator in
Euclidean space," *Contemporary Mathematics* 11, 219–245, 1982.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting: `A = Cl_{0,n}` (`EuclideanCliffordAlgebra n`) with
`|·|₀` read through the coordinates (`euclideanCliffordCoordinateEquiv`), on which every norm
bound below is up to a constant; `D = ∑_{i=0}^m eᵢ ∂/∂xᵢ`, `e₀ = 1`, on `ℝ^{m+1}` acting on the left
(`ckPointDirac`) and on the right (`ckPointRightDirac`);
`E_k(x) = (1/ω_{m+1}) (1/(k−1)!) x̄ x₀^{k−1}/|x|^{m+1}` (`ckPolyFundamentalSolution n (k − 1)`); the
Newtonian potential `Φ_S = E_k ∗ ρδ_S` (`ckNewtonianPotential`); a weak solution of `Dᵏu = f`
in `Ω` (`IsCKWeakSolution`).

Where the formal statement departs from the paper:

* `m = n`, and the paper's `k ≥ 1` is `k + 1`, so `E_k` is `g_{k+1}`
  (`ckPolyFundamentalSolution n k`), `k < m + 1` is `k < n` and `k ≥ m + 1` is `n ≤ k`;
* in 2.1 (i) `E_k ∈ C_∞(ℝ^{m+1} ∖ {0})` gives every `∂^β E_k`; 2.1 (ii) and 2.2 are stated for
  `E_k` and for its derivatives, `∂^β` of order `|β| = i` being the `i`-th Fréchet derivative, the
  bound of 2.2 (A) off `0` and 2.2 (B) as local integrability of `|∂^β E_k|^q`;
* the `(m+1)`-chain or manifold-with-boundary `S` of Theorem 4.1 is a closed Euclidean ball;
* the density `ρ ∈ L_p(S; A)` of §4 is an integrable function vanishing off a compact set `S`
  (`HasCompactSupport`); the test functions of Definition 3.2 (ii) are of class `C^{k+1}` with
  compact support in `Ω`, so a weak solution is tested against more functions than the paper's;
* in Property 3 the potential is a weak solution in `ℝ^{m+1}`, hence in `S̊`; 5.1 is stated for a
  measurable `Ω`;
* in Lemma 4.6 `f ∈ L₁(S; A)` is `f` integrable on `ℝ^{m+1}`, as is `f` vanishing off `S`;
* Lemma 4.15 is stated for `σ₁, σ₂ ≥ 0`, without `σ₁ ≠ σ₂`, as `|σ₁^μ − σ₂^μ| ≤ |σ₁ − σ₂|^μ`;
* in Property 1 `M_{(r)}^{(k)}(co S; A)` is read as `C^∞` with `D^{k+1}Φ_S = 0` off `supp ρ`;
* Property 2 (i) is stated without `k < m + 1` and `p < (m + 1)/k`, which only make the range of
  `r₀` bounded: the proof does not use them;
* Property 2 (iii), Property 4, Theorem 3.8 and 5.2 are stated for `m ≥ 1` (`1 ≤ n`), which the
  proofs use: a line through the singularity of `E_k` is then a null set, and `E_k` is reproduced by
  a radial kernel; Theorem 3.8 is stated without `Ω` connected, which the proof does not use, and with its
  conclusions "`u` agrees a.e. with a function of class `C_r`";
* in Property 4 `ρ ∈ Lip_α(S; A)` is `|ρ(x) − ρ(y)| ≤ C|x − y|^α` on `S`, `0 < α ≤ 1`, and a
  strong `C_k`-solution in `S̊` is `Φ_S` of class `C_k` there with `DᵏΦ_S = ρ`;
* not stated, because the library has no left `A`-distributions on an open `Ω`: Definition 3.2 (i), Theorem 3.6,
  Corollary 3.7 (whose regularity Theorem 3.8 repeats for weak solutions) and 5.3–5.4; nor the
  `(j+1)`-fold layer potentials of 4.2, of which the paper proves nothing.

Each declaration's docstring gives the page. This file is [BP82]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace CliffordAnalysis.BP82

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-! ## §2 -/

/-- **[BP82, 2.1 (i)], p. 224**: `∂^β E_k ∈ C_∞(ℝ^{m+1} ∖ {0}; A)`. -/
theorem section_2_1_i (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) {x | x ≠ 0} :=
  contDiffOn_ckPolyFundamentalSolution k

/-- **[BP82, 2.1 (ii)], p. 224**, `β = 0`: `E_k ∈ L₁^{loc}(ℝ^{m+1}; A)`. -/
theorem section_2_1_ii (k : ℕ) :
    LocallyIntegrable (fun x => 𝔈 n (ckPolyFundamentalSolution n k x)) :=
  locallyIntegrable_ckPolyFundamentalSolution k

/-- **[BP82, 2.1 (ii)], p. 224**: `∂^β E_k ∈ L₁^{loc}(ℝ^{m+1}; A)` for all `|β| ≤ k − 1`. -/
theorem section_2_1_ii_derivatives (k i : ℕ) (hi : i ≤ k) :
    LocallyIntegrable
      (fun z => ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖) :=
  locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution hi

/-- **[BP82, 2.1 (iii)], p. 224**: in `ℝ^{m+1} ∖ {0}`, `DʲE_k = E_k Dʲ = E_{k−j}` for
`j = 0, 1, …, k − 1`. -/
theorem section_2_1_iii (k j : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x ∧
      (ckPointRightDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x :=
  ⟨ckPointDirac_iterate_ckPolyFundamentalSolution j k hx,
    ckPointRightDirac_iterate_ckPolyFundamentalSolution j k hx⟩

/-- **[BP82, 2.1 (iii)], p. 224**: in `ℝ^{m+1} ∖ {0}`, `DᵏE_k = E_k Dᵏ = 0`. -/
theorem section_2_1_iii_self (k : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 ∧
      (ckPointRightDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 :=
  ⟨ckPointDirac_iterate_ckPolyFundamentalSolution_self k hx,
    ckPointRightDirac_iterate_ckPolyFundamentalSolution_self k hx⟩

/-- **[BP82, 2.1 (iv)], p. 224**: in distributional sense `DE_{k+1} = E_{k+1}D = E_k`. -/
theorem section_2_1_iv (k : ℕ) :
    ckDistributionalDirac n (ckOfFun (ckPolyFundamentalSolution n (k + 1))) =
        ckOfFun (ckPolyFundamentalSolution n k) ∧
      ckDistributionalRightDirac n (ckOfFun (ckPolyFundamentalSolution n (k + 1))) =
        ckOfFun (ckPolyFundamentalSolution n k) :=
  ⟨ckDistributionalDirac_ckPolyFundamentalSolution_succ k,
    ckDistributionalRightDirac_ckPolyFundamentalSolution_succ k⟩

/-- **[BP82, 2.1 (iv)], p. 224**: in distributional sense `DᵏE_k = E_kDᵏ = δ`. -/
theorem section_2_1_iv_self (k : ℕ) :
    (ckDistributionalDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) = ckDelta n ∧
      (ckDistributionalRightDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) =
        ckDelta n :=
  ⟨ckDistributionalDirac_iterate_ckPolyFundamentalSolution k,
    ckDistributionalRightDirac_iterate_ckPolyFundamentalSolution k⟩

/-- **[BP82, 2.2], pp. 224–225**, the estimate behind (A)–(B): `|E_k(x)|₀ ≤ C |x|^{k−m−1}`. -/
theorem section_2_2 (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanPoint (n + 1),
      ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C * euclideanNorm z ^ ((k : ℝ) - n) :=
  exists_norm_ckPolyFundamentalSolution_le k

/-- **[BP82, 2.2 (A)], p. 224**: if `k ≥ m + 1`, then `E_k ∈ L_∞^{loc}(ℝ^{m+1}; A)`. -/
theorem section_2_2_A {k : ℕ} (hk : n ≤ k) (R : ℝ) :
    ∃ C : ℝ, ∀ z : EuclideanPoint (n + 1), euclideanNorm z ≤ R →
      ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C :=
  exists_norm_ckPolyFundamentalSolution_le_of_le hk R

/-- **[BP82, 2.2 (B)], p. 225**: if `k < m + 1`, then `E_k ∈ L_{q₀}^{loc}(ℝ^{m+1}; A)` for all
`1 ≤ q₀ < (m+1)/(m+1−k)`. -/
theorem section_2_2_B (k : ℕ) {q : ℝ} (hq : 1 ≤ q) (hqk : q * (n - k) < n + 1) :
    LocallyIntegrable (fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q) :=
  locallyIntegrable_norm_ckPolyFundamentalSolution_rpow k (zero_le_one.trans hq) hqk

/-- **[BP82, 2.2], p. 225**, the derivatives: `∂^β E_k ∈ L_{q_β}^{loc}(ℝ^{m+1}; A)`,
`0 ≤ |β| ≤ k − 1`, where `q_β = +∞` if `k − |β| ≥ m + 1` and `1 ≤ q_β < (m+1)/(m+1−k+|β|)` if
`k − |β| < m + 1`. -/
theorem section_2_2_derivatives (k i : ℕ) (hi : i ≤ k) :
    (n ≤ k - i → ∀ R : ℝ, ∃ C : ℝ, ∀ z : EuclideanPoint (n + 1), z ≠ 0 → euclideanNorm z ≤ R →
      ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ≤ C) ∧
    (k - i < n → ∀ q : ℝ, 1 ≤ q → q * (n - (k - i : ℕ)) < n + 1 →
      LocallyIntegrable (fun z =>
        ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ^ q)) :=
  ⟨fun hk => exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le_of_le hi hk,
    fun _ _ hq hqk =>
      locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution_rpow_of_mul_lt hi (zero_le_one.trans hq) hqk⟩

/-! ## §3, Theorem 3.8 -/


/-- **[BP82, Theorem 3.8], p. 230**: if `u ∈ L₁^{loc}(Ω; A)` is a weak solution of `Dᵏu = f`,
`f ∈ L₁^{loc}(Ω; A)`, then `u ∈ L_{q₀}^{loc}(Ω; A)`. -/
theorem theorem_3_8 (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f)
    {q : ℝ} (hq : 1 ≤ q) (hqk : q * (n - k) < n + 1) :
    LocallyIntegrableOn (fun x => ‖𝔈 n (u x)‖ ^ q) Ω :=
  locallyIntegrableOn_norm_rpow_of_isCKWeakSolution hn k hΩ hu hf hw hq hqk

/-- **[BP82, Theorem 3.8 (i)], p. 230**: if `f ∈ L_∞^{loc}(Ω; A)` then `u ∈ C_{k−1}(Ω; A)`. -/
theorem theorem_3_8_i (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hfb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, ‖𝔈 n (f x)‖ ≤ C)
    (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ k (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v :=
  exists_contDiffOn_ae_eq_of_isCKWeakSolution_bounded hn k hΩ hu hf hfb hw

/-- **[BP82, Theorem 3.8 (ii)], p. 230**: if `f ∈ C_r(Ω; A)` then `u ∈ C_{r+k−1}(Ω; A)`. -/
theorem theorem_3_8_ii (hn : 1 ≤ n) (k r : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : ContDiffOn ℝ r (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v :=
  exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn hn k r hΩ hu hf hw

/-- **[BP82, Theorem 3.8 (iii)], p. 230**: if `f ∈ C_∞(Ω; A)` then `u ∈ C_∞(Ω; A)`. -/
theorem theorem_3_8_iii (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : ContDiffOn ℝ ∞ (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v :=
  exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn_infty hn k hΩ hu hf hw

/-! ## §4 -/

/-- **[BP82, Theorem 4.1], pp. 230–231**, `x ∈ S̊`, on a ball: for `f ∈ C_k(Ω; A)`,
`∑_{j<k} (−1)ʲ ∫_{∂S} E_{j+1}(y − x) dσ_y Dʲf(y) − (−1)^{k−1} ∫_S E_k(y − x) Dᵏf(y) dy = f(x)`. -/
theorem theorem_4_1_inside (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) +
      (-1 : ℝ) ^ (k + 1) • ∫ y in euclideanBall c R,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) :=
  ckCoords_eq_sum_ckBallFlux_add k hx hU hsub hf

/-- **[BP82, Theorem 4.1], pp. 230–231**, `x ∈ co S`, on a ball:
`∑_{j<k} (−1)ʲ ∫_{∂S} E_{j+1}(y − x) dσ_y Dʲf(y) = (−1)^{k−1} ∫_S E_k(y − x) Dᵏf(y) dy`. -/
theorem theorem_4_1_outside (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hx : x ∉ euclideanClosedBall c R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) =
      (-1 : ℝ) ^ k • ∫ y in euclideanBall c R,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) :=
  sum_ckBallFlux_eq_integral_of_notMem k hR hx hU hsub hf

/-- **[BP82, 4.2], p. 232**: the Newtonian potential `Φ_S(x) = ∫_S E_k(x − y) ρ(y) dy^{m+1}`. -/
theorem section_4_2 (k : ℕ) (ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) :
    𝔈 n (ckNewtonianPotential k ρ x) = ∫ y, 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y) :=
  coords_ckNewtonianPotential k ρ x

/-- **[BP82, Property 1], p. 232**, the limit: if `ρ ∈ L₁(S; A)` and `k < m + 1`, then
`lim_{|x|→+∞} Φ_S(x) = 0`. -/
theorem property_1 {k : ℕ} (hk : k < n) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    Tendsto (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (cocompact _) (𝓝 0) :=
  tendsto_ckNewtonianPotential_cocompact hk hρ hρc

/-- **[BP82, Property 1], p. 232**: if `ρ ∈ L₁(S; A)` then `Φ_S ∈ M_{(r)}^{(k)}(co S; A)`: smooth
and left `k`-monogenic off `S`. -/
theorem property_1_monogenic (k : ℕ) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    ContDiffOn ℝ ∞ (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (tsupport ρ)ᶜ ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k ρ)) 0 (tsupport ρ)ᶜ :=
  ⟨contDiffOn_ckNewtonianPotential k hρ hρc, ckPointDirac_iterate_ckNewtonianPotential_eq_zero k hρ hρc⟩

/-- **[BP82, Property 2 (i)], p. 234**: if `ρ ∈ L_p(S; A)`, `k < m + 1` and `1 ≤ p < (m+1)/k`,
then `Φ_S ∈ L_{r₀}^{loc}(ℝ^{m+1}; A)` for `p ≤ r₀ < p(m+1)/(m+1−kp)`. -/
theorem property_2_i (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) (hρc : HasCompactSupport ρ)
    {r : ℝ} (hr : p ≤ r) (hrp : r * (n + 1 - (k + 1) * p) < p * (n + 1)) :
    LocallyIntegrable (fun x => ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ^ r) :=
  locallyIntegrable_norm_ckNewtonianPotential_rpow k hp hρ hρc hr hrp

/-- **[BP82, Property 2 (ii)], p. 234**: if `k ≥ m + 1` and `1 ≤ p < +∞`, or `k < m + 1` and
`(m+1)/k < p < +∞`, then `Φ_S ∈ C₀(ℝ^{m+1}; A)` and `|Φ_S(x)|₀ ≤ M ‖ρ‖_{L_p(S)}` for all
`x ∈ S`. -/
theorem property_2_ii (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (hkp : n ≤ k ∨ (k < n ∧ n + 1 < p * (k + 1))) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) :
    ∃ M : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) → (∀ y ∉ S, ρ y = 0) →
      Continuous (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) ∧
        ∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
          M * (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal :=
  exists_continuous_and_norm_ckNewtonianPotential_le k hp hkp hS

/-- **[BP82, Property 2 (iii)], p. 234**: if `p = +∞` then `Φ_S ∈ C_{k−1}(ℝ^{m+1}; A)`. -/
theorem property_2_iii (hn : 1 ≤ n) (k : ℕ) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) ∞) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ k (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) :=
  contDiff_ckNewtonianPotential_of_memLp_top hn k hρ hρc

/-- **[BP82, Property 3], p. 235**: if `ρ ∈ L_p(S; A)`, `1 ≤ p ≤ +∞`, the Newtonian potential
`Φ_S` is a weak solution of `Dᵏu = ρ` in `S̊`. -/
theorem property_3 (k : ℕ) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    IsCKWeakSolution k univ (ckNewtonianPotential k ρ) ρ :=
  isCKWeakSolution_ckNewtonianPotential k hρ hρc

/-- **[BP82, Property 4], p. 236**: if `ρ ∈ Lip_α(S; A)` then `Φ_S` is a strong `C_k`-solution
of `Dᵏu = ρ` in `S̊`. -/
theorem property_4 (hn : 1 ≤ n) (k : ℕ) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hρS : ∀ y ∉ S, ρ y = 0)
    {α C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hρ : ∀ x ∈ S, ∀ y ∈ S, ‖𝔈 n (ρ x) - 𝔈 n (ρ y)‖ ≤ C * euclideanNorm (x - y) ^ α) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (interior S) ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k ρ)) ρ (interior S) :=
  contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_of_holder hn k hS hρS hα hα1 hρ

/-- **[BP82, Lemma 4.6], p. 233**: if `f ∈ L₁(S; A)` then `lim_{h→0} ‖f(x + h) − f(x)‖_{L₁(S)} = 0`.
-/
theorem lemma_4_6 {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Integrable (fun y => 𝔈 n (f y))) :
    Tendsto (fun h : EuclideanPoint (n + 1) => ∫ x, ‖𝔈 n (f (x + h)) - 𝔈 n (f x)‖) (𝓝 0) (𝓝 0) :=
  ClassicalAnalysis.tendsto_integral_norm_comp_add_sub hf

/-- **[BP82, Lemma 4.10], p. 237**: `I = ∫_S |u − x|^{−α} |u − y|^{−β} du^{m+1}`,
`0 < α, β < m + 1`, `x, y ∈ S`, satisfies `I ≤ M' |x − y|^{m+1−α−β}` if `α + β > m + 1`,
`I ≤ M'' + C |ln |x − y||` if `α + β = m + 1` and `I ≤ M'''` if `α + β < m + 1`. -/
theorem lemma_4_10 {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) {α β : ℝ} (hα : 0 < α)
    (hαn : α < n + 1) (hβ : 0 < β) (hβn : β < n + 1) :
    ∃ M C : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (n + 1 < α + β → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M * euclideanNorm (x - y) ^ (n + 1 - α - β)) ∧
      (α + β = n + 1 → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M + C * |Real.log (euclideanNorm (x - y))|) ∧
      (α + β < n + 1 → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M) :=
  exists_setIntegral_rpow_neg_mul_rpow_neg_le hS hα hαn hβ hβn

/-- **[BP82, Lemma 4.15], p. 241**: let `σ₁, σ₂ > 0`, `σ₁ ≠ σ₂` and `0 ≤ μ ≤ 1`; then
`|σ₁^μ − σ₂^μ| / |σ₁ − σ₂|^μ ≤ 1`. -/
theorem lemma_4_15 {σ₁ σ₂ μ : ℝ} (h₁ : 0 ≤ σ₁) (h₂ : 0 ≤ σ₂) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |σ₁ ^ μ - σ₂ ^ μ| ≤ |σ₁ - σ₂| ^ μ :=
  abs_rpow_sub_rpow_le h₁ h₂ hμ hμ1

/-- **[BP82, Property 5], p. 237**: if `ρ ∈ L_p(S; A)` with `m + 1 < p < +∞`, then `Φ_S` is
Hölder continuous on `S` with exponent `α = 1 − (m+1)/p`; for `k = 1`, in the whole space. -/
theorem property_5 (k : ℕ) {p : ℝ} (hp : n + 1 < p) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) (hρS : ∀ y ∉ S, ρ y = 0) :
    (∃ C : ℝ, ∀ x ∈ S, ∀ y ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x) -
      𝔈 n (ckNewtonianPotential k ρ y)‖ ≤ C * euclideanNorm (x - y) ^ (1 - (n + 1) / p)) ∧
    (k = 0 → ∃ C : ℝ, ∀ x y, ‖𝔈 n (ckNewtonianPotential k ρ x) -
      𝔈 n (ckNewtonianPotential k ρ y)‖ ≤ C * euclideanNorm (x - y) ^ (1 - (n + 1) / p)) :=
  exists_holder_ckNewtonianPotential k hp hS hρ hρS

/-- **[BP82, Property 6], p. 239**: if `ρ ∈ C₀(S; A)` then `|Φ_S(x)|₀ ≤ M sup_S |ρ|₀` for all
`x ∈ S`, and `|Φ_S(x) − Φ_S(y)|₀ ≤ M₁ sup_S |ρ|₀ |x − y| ln(2R/|x − y|)` for `x, y ∈ S`,
`R = diam S`. -/
theorem property_6 (k : ℕ) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) {R : ℝ}
    (hR : ∀ x ∈ S, ∀ y ∈ S, euclideanNorm (x - y) ≤ R) :
    ∃ M M₁ : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContinuousOn (fun y => 𝔈 n (ρ y)) S → (∀ y ∉ S, ρ y = 0) → ∀ B : ℝ,
      (∀ y ∈ S, ‖𝔈 n (ρ y)‖ ≤ B) →
      (∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤ M * B) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖𝔈 n (ckNewtonianPotential k ρ x) -
        𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
          M₁ * B * euclideanNorm (x - y) * Real.log (2 * R / euclideanNorm (x - y)) :=
  exists_norm_ckNewtonianPotential_le_and_sub_le_of_continuousOn k hS hR

/-- **[BP82, Property 7], p. 240**: if `ρ ∈ L_∞(S; A)` the estimates of Property 6 hold with the
essential supremum. -/
theorem property_7 (k : ℕ) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) {R : ℝ}
    (hR : ∀ x ∈ S, ∀ y ∈ S, euclideanNorm (x - y) ≤ R) :
    ∃ M M₁ : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) ∞ → (∀ y ∉ S, ρ y = 0) → ∀ B : ℝ,
      (∀ᵐ y, ‖𝔈 n (ρ y)‖ ≤ B) →
      (∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤ M * B) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖𝔈 n (ckNewtonianPotential k ρ x) -
        𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
          M₁ * B * euclideanNorm (x - y) * Real.log (2 * R / euclideanNorm (x - y)) :=
  let ⟨M, M₁, h⟩ := exists_norm_ckNewtonianPotential_le_and_sub_le k hS hR
  ⟨M, M₁, fun ρ hρ => h ρ hρ.aestronglyMeasurable⟩

/-- **[BP82, Property 8], p. 241**: if `ρ ∈ L_p(S; A)` with `1 < (m+1)/k < p < m/(k−1)`, then
`|Φ_S(x)|₀ ≤ M ‖ρ‖_{L_p(S)}` for all `x ∈ ℝ^{m+1}`; if `k = m + 1`, for arbitrary `p`. -/
theorem property_8 (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (hkp : (n + 1 < p * (k + 1) ∧ p * k < n) ∨ k = n) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) :
    ∃ M : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) → (∀ y ∉ S, ρ y = 0) → ∀ x,
        ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
          M * (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal :=
  exists_norm_ckNewtonianPotential_le_eLpNorm k hp hkp hS

/-! ## §5 -/

/-- **[BP82, 5.1], pp. 242–243**: for `Ω` open and bounded and `f ∈ L₁(Ω; A)` extended by `0`
to `f̃`, `E_k ∗ f̃` is a weak solution of `Dᵏu = f` in `Ω`. -/
theorem section_5_1 (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IntegrableOn (fun y => 𝔈 n (f y)) Ω) :
    IsCKWeakSolution k Ω (ckNewtonianPotential k (Ω.indicator f)) f :=
  isCKWeakSolution_ckNewtonianPotential_indicator k hΩ hΩm hf

/-- **[BP82, 5.2], p. 243**: if `f ∈ C_r(Ω; A)`, `r ≥ 1`, on `Ω` open and bounded, then `E_k ∗ f̃`
is a strong `C_{r+k−1}`-solution of `Dᵏu = f` in `Ω`. -/
theorem section_5_2 (hn : 1 ≤ n) (k r : ℕ) (hr : 1 ≤ r) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ r (fun x => 𝔈 n (f x)) Ω) (hfi : IntegrableOn (fun x => 𝔈 n (f x)) Ω) :
    ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k (Ω.indicator f) x)) Ω ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k (Ω.indicator f))) f Ω :=
  contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_indicator hn k r hr hΩ hb hf hfi

end CliffordAnalysis.BP82
