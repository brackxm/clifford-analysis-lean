/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionMittagLeffler

/-!
# [Bra76b]: Non-(k)-monogenic points of functions of a quaternion variable

F. Brackx, "Non-(k)-monogenic points of functions of a quaternion variable," in *Function
Theoretic Methods for Partial Differential Equations*, Lecture Notes in Mathematics 561, Springer,
1976, 138–149.

The paper's numbered results, each stated as the paper states it and proved by one declaration
of the library.  The setting is [Bra76a]'s: `f : ℝ⁴ → ℍ`, `D = ∂₀ + i∂₁ + j∂₂ + k∂₃` on the left
(`quaternionDirac`), `f` left-`(k)`-monogenic in `Ω` when `f ∈ C_k(Ω)` and `Dᵏf = 0` there
[Bra76b, Definition 1.1].  The library proves Theorems 1.7 and 6.1 for `Cl_{0,N}`-valued
functions on `ℝᴺ` (`Harmonic/PolyharmonicConvergence.lean`, `Harmonic/PolymonogenicSingularity.lean`);
`FunctionTheory/Polymonogenic/PolymonogenicQuaternionConvergence.lean` reads the first back in `ℍ`, and
`FunctionTheory/Polymonogenic/PolymonogenicQuaternionSingularity.lean` proves the second there, and
`FunctionTheory/Polymonogenic/PolymonogenicQuaternionCauchyIntegral.lean` Theorems 2.1 (i) and 2.2 (i), and
`FunctionTheory/Quaternion/QuaternionTaylorBall.lean` Theorem 2.1 (ii), `FunctionTheory/Quaternion/QuaternionOuterSeries.lean`
Theorem 2.2 (ii), `FunctionTheory/Quaternion/QuaternionLaurent.lean` Theorem 3.1, 
`FunctionTheory/Quaternion/QuaternionLaurentDirac.lean` Theorem 3.2, and `FunctionTheory/Quaternion/QuaternionPoles.lean`
§§4, 5 and 7, and `FunctionTheory/Quaternion/QuaternionLaurentUnique.lean` Theorem 3.3, and
`FunctionTheory/Quaternion/QuaternionMittagLeffler.lean` Theorem 5.2, the order of the poles coming from
`FunctionTheory/Quaternion/QuaternionPrincipalPart.lean`.

Where the formal statement departs from the paper:

* the sequence is `f : ℕ → ℝ⁴ → ℍ` and its limit `g`, the paper's `(fₙ)` and `f`;
* in Theorems 2.1 (i) and 2.2 (i) the integral is written as in [Bra76a, Theorem 4.1],
  `∑_{j<k} (−1)ʲ ∫_{∂B} g_{j+1}(u − x) dσ_u Dʲg(u)` with `g_{j+1}(u − x) = (1/ω₄)((u − x)‾/ρ⁴)
  (u₀ − x₀)ʲ/j!`, the paper's integrand; "`g` of class `C^{k−1}` on `∂B`" is read on an open set
  containing the sphere, and `co B` as `|x| > R`, where the paper's series live;
* Theorem 6.1 states Definition 6.1 inline, an extension being a function equal to `f` on
  `Ω ∖ {0}`; the paper's `B(0, R) ∖ {0} ⊂ Ω` is not needed, and `|·|` on `Dʲf` is the norm of `ℍ`;
* in Theorem 2.1 (ii) the coefficients are written as `∂^{n−m}Dᵐf(0)`, the paper's second form
  of them, and Fueter's `P_{l₁…l_{n−m}}` as `(1/(n−m)!) z_{s₁} ⋯ z_{s_{n−m}}` over all sequences
  `s`, as in [Bra76a, Theorem 9.1 (ii)]; the library proves the expansion on all of `B(0, R)`
  (`hasSum_fueterSeries_of_euclideanBall_subset`);
* in Theorem 2.2 (ii) the outer functions are `Q_s(x) = (−1)^{n+1} ∂ⁿg₁(x)/∂x_{s₁}⋯∂x_{sₙ}`
  (`quaternionOuterFunction`), the constant `1/ω₄` of the kernel in `Q_s` rather than in the
  coefficients, and the coefficients are `∫ z_{s₁}(u) ⋯ z_{s_{n−m}}(u) dσ_u ∑_j ((−u₀)^{j−m}/(j−m)!)
  Dʲg(u)` with the `1/(n−m)!` of Fueter's `P` in front, the sum over all sequences `s`; the library
  proves the expansion for all `|x| > R` (`hasSum_quaternionCauchyTypeIntegral_outer`);
* in Theorem 3.1 the annulus is read with Euclidean norms, `r < |x| < R`, and both series are
  summed together over `n`; the inner coefficients are written as in Theorem 2.1 (ii),
  `a^{(m)}_s = ∂_s Dᵐf₂(0)`, `f₂` the Cauchy-type integral of `f` over `|u| = R₁`, and the outer ones
  as in Theorem 2.2 (ii) over `|u| = r₁`, with the sign of the inner sphere; the paper's integrals
  over a middle sphere `|u| = R*`, equal to these by Stokes' theorem, are not stated, nor its
  integral form of `a`; the library proves the expansion in all of `r₁ < |x| < R₁`
  (`hasSum_quaternionLaurent`);
* Theorem 3.2 is stated as: `D` applied to each group of the Laurent expansion, summed over
  `n`, gives `Df`; the library shows that `D` of the `n`-th group is the `(n−1)`-th group of the
  Laurent expansion of `Df` (`hasSum_quaternionDirac_quaternionLaurent`), the paper's outline;
* Definitions 4.1–4.4, 5.1 and 7.1 are stated as equivalences with the library's definitions
  (`IsQuaternionNonMonogenicPoint`, `IsQuaternionIsolatedPoint`, `IsQuaternionPole`,
  `IsQuaternionEssentialPoint`, `IsQuaternionMeromorphic`, `quaternionResidue`); "the second series
  breaks off from `n ≥ m`" is read as: its terms of degree `n ≥ m` in Fueter's polynomials vanish
  on every sphere of the annulus, the terms written as in Theorem 2.2 (ii); the residue is
  defined by Theorem 7.1's formula on a sphere `|u − a| = ρ`, which Definition 7.1 shows to be the
  coefficient `b₀^{(0)}` and Theorem 7.1 independent of `ρ`; `ρ_x² · x · f(x)` in Theorem 7.2 is
  `|x|² (x f(x))`, the quaternion product;
* in Theorem 5.1 the series is grouped by total degree, as in Theorem 3.1, with the coefficients
  of Theorem 2.1 (ii);
* in Theorem 7.3 the manifold-with-boundary `S` is a closed Euclidean ball, `Ω` an open `U`
  containing it minus the points, and the residues are taken on all small spheres about the
  `a_s`; the residue at `a_s` is the paper's flux of `∑_j ((−x₀)ʲ/j!) Dʲf`, with `x₀` not
  shifted by `a_{s,0}`, as in its proof;
* in Theorem 3.3 the series converge locally uniformly, the `D`-derived series then converging
  too by Weierstrass's theorem; Fueter's `P_{l₁…lₙ}` is `(1/n!) fueterSym`, the outer functions
  `X_{l₁…lₙ}` are `Q_s` (`quaternionOuterFunction`), the sums run over all sequences, and the
  conclusion `f₁ = f₁′`, `f₂ = f₂′` is stated for the Cauchy-type integrals of Theorem 3.1 on any two
  spheres `r < ρ₁ < |x| < ρ₂ < R`;
* Theorem 5.2 is the paper's case C, infinitely many poles: the points are an injective sequence
  `a : ℕ → ℝ⁴`, `S` its range; the orders `m(a_i)` are positive, and each `a_i` is assumed a
  non-left-`(k)`-monogenic point of `G_i`, which the paper leaves implicit (with all `b = 0` there is
  no pole); "`f` has principal part `G_i` at `a_i`" is read as: `f = G_i + h` on a ball about `a_i`,
  `h` left-`(k)`-monogenic there; the outer functions `X_{l₁…lₙ}` are `Q_s`
  (`quaternionOuterFunction`), the sums running over all sequences, and the coefficients
  `b^{(s)}_{l₁…lₙ}(a_i)` are `b i n s l`.

Each declaration's docstring gives the page. This file is [Bra76b]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Bra76b

local notation "ℍ" => Quaternion ℝ

/-- **[Bra76b, Theorem 1.7], p. 140** (Weierstrass): if a sequence of left-`(k)`-monogenic
functions in `Ω` converges uniformly on the compact subsets of `Ω` to a function `g`, then `g` is
left-`(k)`-monogenic in `Ω`. -/
theorem theorem_1_7 {k : ℕ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : ℕ → EuclideanPoint 4 → ℍ} {g : EuclideanPoint 4 → ℍ}
    (hf : ∀ n, ContDiffOn ℝ k (f n) U ∧ EqOn (quaternionDirac^[k] (f n)) 0 U)
    (hlim : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn f g atTop K) :
    ContDiffOn ℝ k g U ∧ EqOn (quaternionDirac^[k] g) 0 U :=
  have h := quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn hU
    (Eventually.of_forall hf) ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 hlim)
  ⟨h.1.of_le (by exact_mod_cast le_top), h.2⟩

/-- **[Bra76b, Theorem 2.1 (i)], p. 140**: if `g` is `(k − 1)`-times continuously differentiable on
the boundary of the ball `B(0, R)`, the function `f(x) = ∑_{j<k} (−1)ʲ ∫_{∂B} g_{j+1}(u − x) dσ_u
Dʲg(u)` is left-`(k)`-monogenic in `B`. -/
theorem theorem_2_1_i {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) :
    ContDiffOn ℝ k (fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) (euclideanBall 0 R) ∧
      EqOn (quaternionDirac^[k] fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) 0 (euclideanBall 0 R) :=
  have h := quaternionCauchyTypeIntegral_dirac_spec hR hU (fun u hu => hsub u (by simpa using hu)) hg
  ⟨(h.1.of_le (by exact_mod_cast le_top)).mono fun x hx => ne_of_lt hx, fun x hx => h.2 (ne_of_lt hx)⟩

/-- **[Bra76b, Theorem 2.1 (ii)], p. 141**: under the hypothesis of (i), in
`B_Y = B(0, (√2 − 1)R)` the function `f` of (2.1) is the sum of its second Taylor series
`∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x) a^{(m)}_{l₁…l_{n−m}}`, with coefficients
`a^{(m)}_{l₁…l_{n−m}} = ∂^{n−m}Dᵐf(0)/∂x_{l₁}⋯∂x_{l_{n−m}}`. -/
theorem theorem_2_1_ii {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanBall 0 ((Real.sqrt 2 - 1) * R)) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (fueterProduct s x *
        quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] fun x =>
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
            (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) 0))
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) := by
  have h := theorem_2_1_i hR hU hsub hg
  simpa only [sub_zero, Pi.zero_apply] using hasSum_fueterSeries_of_euclideanBall_subset
    (isOpen_euclideanBall 0 R) h.1 h.2 subset_rfl (euclideanBall_sqrt_two_sub_one_subset hR hx)

/-- **[Bra76b, Theorem 2.2 (i)], p. 141**: under the same hypothesis the same integral, for `x`
outside the closed ball, is left-`(k)`-monogenic in `co B`. -/
theorem theorem_2_2_i {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) :
    ContDiffOn ℝ k (fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) {x | R < euclideanNorm x} ∧
      EqOn (quaternionDirac^[k] fun x => ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) 0
        {x | R < euclideanNorm x} :=
  have h := quaternionCauchyTypeIntegral_dirac_spec hR hU (fun u hu => hsub u (by simpa using hu)) hg
  ⟨(h.1.of_le (by exact_mod_cast le_top)).mono fun x hx => by simpa using (ne_of_lt hx).symm,
    fun x hx => h.2 (by simpa using (ne_of_lt hx).symm)⟩

/-- **[Bra76b, Theorem 2.2 (ii)], p. 141**: under the hypothesis of (i), in
`co B_Y = co B(0, (√2 + 1)R)` the function `f'` is
`∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) Q_{l₁…l_{n−m}}(x) b^{(m)}_{l₁…l_{n−m}}`, with `Q_l` the derivatives of
the Cauchy kernel and `b^{(m)}_l = ∫_{∂B} P_l(u) dσ_u ∑_{j=m}^{k−1} ((−u₀)^{j−m}/(j−m)!) Dʲg(u)`. -/
theorem theorem_2_2_ii {k : ℕ} {R : ℝ} (hR : 0 < R) {g : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : ∀ u, euclideanNorm u = R → u ∈ U)
    (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) {x : EuclideanPoint 4}
    (hx : (Real.sqrt 2 + 1) * R < euclideanNorm x) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) • (quaternionOuterFunction s x *
        quaternionBallFlux 0 R (fueterProduct s) fun u => ∑ j ∈ Finset.Ico m k,
          ((-u 0) ^ (j - m) / (j - m).factorial) • (quaternionDirac^[j] g) u))
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R
        (fun y => quaternionKernel (j + 1) (y - x)) (quaternionDirac^[j] g)) :=
  hasSum_quaternionCauchyTypeIntegral_outer hR (continuous_quaternionDirac_iterate_sphere hR hU hsub hg)
    (lt_of_sqrt_two_add_one_mul_lt hR hx)

/-- **[Bra76b, Theorem 3.1], p. 142** (Laurent's expansion): if `f` is left-`(k)`-monogenic
in an open annulus `G = B(0, R) ∖ B̄(0, r)` which satisfies the conditions (S), `r < r₁ < R₁ < R` with
`(√2 + 1)r₁ < (√2 − 1)R₁`, then in the associated Laurent domain
`G* = B(0, (√2 − 1)R₁) ∖ B̄(0, (√2 + 1)r₁)`,
`f(x) = ∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) P_{l₁…l_{n−m}}(x) a^{(m)}_{l₁…l_{n−m}} +
∑ₙ ∑_{m<k} ∑_{(l)} (x₀ᵐ/m!) Q_{l₁…l_{n−m}}(x) b^{(m)}_{l₁…l_{n−m}}`. -/
theorem theorem_3_1 {k : ℕ} (hk : 0 < k) {r R r₁ R₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hRR : R₁ < R)
    (hS : (Real.sqrt 2 + 1) * r₁ < (Real.sqrt 2 - 1) * R₁) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (euclideanAnnulus 0 r R))
    (hD : EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 r R)) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 ((Real.sqrt 2 + 1) * r₁) ((Real.sqrt 2 - 1) * R₁)) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] fun y =>
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R₁
            (fun u => quaternionKernel (j + 1) (u - y)) (quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s x * quaternionBallFlux 0 r₁ (fueterProduct s) fun u =>
          ∑ j ∈ Finset.Ico m k, ((-u 0) ^ (j - m) / (j - m).factorial) • (quaternionDirac^[j] f) u))
      (f x) :=
  hasSum_quaternionLaurent_laurentDomain hk hr hrr hRR hS hf hD hx

/-- **[Bra76b, Theorem 3.2], p. 143**: if `f` is left-`(k)`-monogenic in an open annulus which
satisfies the conditions (S), then the Laurent expansion of `f` in an associated Laurent domain may
be "D-derived" term by term. -/
theorem theorem_3_2 {k : ℕ} (hk : 0 < k) {r R r₁ R₁ : ℝ} (hr : 0 < r) (hrr : r < r₁) (hRR : R₁ < R)
    (hS : (Real.sqrt 2 + 1) * r₁ < (Real.sqrt 2 - 1) * R₁) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (euclideanAnnulus 0 r R))
    (hD : EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus 0 r R)) {x : EuclideanPoint 4}
    (hx : x ∈ euclideanAnnulus 0 ((Real.sqrt 2 + 1) * r₁) ((Real.sqrt 2 - 1) * R₁)) :
    HasSum (fun n => quaternionDirac (fun y => ∑ m ∈ Finset.range (min k (n + 1)),
      ∑ s : Fin (n - m) → Fin 3, (y 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s y * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] fun z =>
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 R₁
            (fun u => quaternionKernel (j + 1) (u - z)) (quaternionDirac^[j] f)) 0 -
        quaternionOuterFunction s y * quaternionBallFlux 0 r₁ (fueterProduct s) fun u =>
          ∑ j ∈ Finset.Ico m k, ((-u 0) ^ (j - m) / (j - m).factorial) • (quaternionDirac^[j] f) u)) x)
      (quaternionDirac f x) :=
  hasSum_quaternionDirac_quaternionLaurent_laurentDomain hk hr hrr hRR hS hf hD hx

/-- **[Bra76b, Theorem 3.3], p. 143**: the Laurent expansion of a left-`(k)`-monogenic function in an
associated Laurent domain is unique: given two series converging (locally) uniformly in `B̊(0, R)`,
respectively `co B̄(0, r)`, `f₁′(x) = ∑ₙ ∑_{(l)} P_{l₁…lₙ}(x) ∑_{m<k} (x₀ᵐ/m!) a′^{(m)}_{l₁…lₙ}` and
`−f₂′(x) = ∑ₙ ∑_{(l)} X_{l₁…lₙ}(x) ∑_{m<k} (x₀ᵐ/m!) b′^{(m)}_{l₁…lₙ}`, and `f = f₁′ + f₂′`, the first and
second series `f₁`, `f₂` of `f` (Theorem 3.1) are `f₁′` and `f₂′` in `G`. -/
theorem theorem_3_3 {k : ℕ} (hk : 0 < k) {r R : ℝ} (hr : 0 ≤ r)
    (a b : (n : ℕ) → ℕ → (Fin n → Fin 3) → ℍ) {f₁' f₂' : EuclideanPoint 4 → ℍ}
    (h₁ : TendstoLocallyUniformlyOn (fun N (x : EuclideanPoint 4) => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, (x 0 ^ m / (m.factorial : ℝ)) • ((n.factorial : ℝ)⁻¹ •
        (fueterSym s x * a n m s)))
      f₁' Filter.atTop (euclideanBall 0 R))
    (h₂ : TendstoLocallyUniformlyOn (fun N (x : EuclideanPoint 4) => ∑ n ∈ Finset.range N, ∑ s : Fin n → Fin 3,
      ∑ m ∈ Finset.range k, (x 0 ^ m / (m.factorial : ℝ)) • (quaternionOuterFunction s x * b n m s))
      (fun x => -f₂' x) Filter.atTop {x | r < euclideanNorm x})
    {ρ₁ ρ₂ : ℝ} (h1 : r < ρ₁) (h2 : ρ₂ < R) {x : EuclideanPoint 4} (hx1 : ρ₁ < euclideanNorm x)
    (hx2 : euclideanNorm x < ρ₂) :
    (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 ρ₂
      (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] fun y => f₁' y + f₂' y)) =
        f₁' x ∧
      -(∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • quaternionBallFlux 0 ρ₁
        (fun u => quaternionKernel (j + 1) (u - x)) (quaternionDirac^[j] fun y => f₁' y + f₂' y)) =
        f₂' x := by
  have h := quaternionLaurent_unique hk hr a b h₁ h₂ h1 h2 hx1 hx2
  simp only [sub_neg_eq_add] at h
  exact ⟨h.1, neg_eq_iff_eq_neg.2 h.2⟩

/-- **[Bra76b, Definition 4.1], p. 143**: `a` is a non-left-`(k)`-monogenic point of `f` iff there
is no open neighbourhood of `a` in which `f` is left-`(k)`-monogenic. -/
theorem definition_4_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) :
    IsQuaternionNonMonogenicPoint k f a ↔ ¬ ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧
      ContDiffOn ℝ k f V ∧ EqOn (quaternionDirac^[k] f) 0 V :=
  Iff.rfl

/-- **[Bra76b, Definition 4.2], p. 143**: the non-left-`(k)`-monogenic point `a` of `f` is isolated
iff there exist `r` and `R` so that `f` is left-`(k)`-monogenic in `B(a, R) ∖ B̄(a, r)`, however
small `r` may be. -/
theorem definition_4_2 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) :
    IsQuaternionIsolatedPoint k f a ↔ IsQuaternionNonMonogenicPoint k f a ∧ ∃ R, 0 < R ∧
      ∀ r, 0 < r → r < R → ContDiffOn ℝ k f (euclideanAnnulus a r R) ∧
        EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus a r R) :=
  Iff.rfl

/-- **[Bra76b, Definition 4.3], pp. 143–144**: `a` is a left-`(k)`-pole of order `m` of `f` iff
(i) `a` is an isolated non-left-`(k)`-monogenic point of `f`; (ii) the second series of `f` breaks
off from `n ≥ m`. -/
theorem definition_4_3 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (m : ℕ) :
    IsQuaternionPole k f a m ↔ 0 < m ∧ IsQuaternionNonMonogenicPoint k f a ∧ ∃ R,
      IsQuaternionMonogenicNear k f a R ∧ ∀ ρ, 0 < ρ → ρ < R → ∀ j < k, ∀ n, m ≤ n →
        ∀ x, x ≠ a → quaternionSecondSeriesTerm k f a ρ j n x = 0 :=
  Iff.rfl

/-- **[Bra76b, Definition 4.4], p. 144**: an isolated non-left-`(k)`-monogenic point of `f` is
essential iff the second series of `f` does not break off. -/
theorem definition_4_4 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) :
    IsQuaternionEssentialPoint k f a ↔ IsQuaternionIsolatedPoint k f a ∧
      ∀ m, ¬ IsQuaternionPole k f a m :=
  Iff.rfl

/-- **[Bra76b, Definition 5.1], p. 144**: `f` is `(k)`-meromorphic in `Ω` iff there exists `S ⊆ Ω`
so that (i) `S` does not contain an accumulation point in `Ω`; (ii) `f` is `(k)`-monogenic in
`Ω ∖ S`; (iii) `f` has a `(k)`-pole in each point of `S`. -/
theorem definition_5_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (Ω : Set (EuclideanPoint 4)) :
    IsQuaternionMeromorphic k f Ω ↔ ∃ S ⊆ Ω, (∀ a ∈ Ω, ¬ AccPt a (𝓟 S)) ∧
      ContDiffOn ℝ k f (Ω \ S) ∧ EqOn (quaternionDirac^[k] f) 0 (Ω \ S) ∧
        ∀ a ∈ S, ∃ m, IsQuaternionPole k f a m :=
  Iff.rfl

/-- **[Bra76b, Theorem 5.1], p. 144**: if `f` is left-`(k)`-entire, then in `ℝ⁴`
`f(x) = ∑ₙ ∑_{(l)} P_{l₁…lₙ}(x) ∑_{s<k} (x₀ˢ/s!) a^{(s)}_{l₁…lₙ}`. -/
theorem theorem_5_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} (hf : ContDiff ℝ k f)
    (hD : ∀ x, (quaternionDirac^[k] f) x = 0) (x : EuclideanPoint 4) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] f) 0))
      (f x) :=
  hasSum_fueterSeries_of_entire hf hD x

/-- **[Bra76b, Theorem 5.2], p. 145** (Mittag-Leffler): let `S = {a_i : i ∈ ℕ}` have no accumulation
point in `ℝ⁴`, and let there correspond to each `a_i` an `m(a_i) ∈ ℕ` and a function
`G_i(x) = ∑_{n<m(a_i)} ∑_{s<k} ∑_{(l)} ((x₀ − a_{i,0})ˢ/s!) X_{l₁…lₙ}(x − a_i) b^{(s)}_{l₁…lₙ}(a_i)`; then
there exists at least one function which is left-`(k)`-meromorphic in `ℝ⁴` and has `a_i` as a
left-`(k)`-pole of order `m(a_i)` with principal part `G_i`, for all `i ∈ ℕ`. -/
theorem theorem_5_2 {k : ℕ} {a : ℕ → EuclideanPoint 4} (ha : Function.Injective a)
    (hacc : ∀ x, ¬ AccPt x (𝓟 (range a))) {m : ℕ → ℕ} (hm : ∀ i, 0 < m i)
    (b : ℕ → (n : ℕ) → ℕ → (Fin n → Fin 3) → ℍ)
    (hG : ∀ i, IsQuaternionNonMonogenicPoint k (fun x : EuclideanPoint 4 =>
      ∑ n ∈ Finset.range (m i), ∑ s ∈ Finset.range k, ∑ l : Fin n → Fin 3,
        ((x 0 - a i 0) ^ s / (s.factorial : ℝ)) • (quaternionOuterFunction l (x - a i) * b i n s l))
      (a i)) :
    ∃ f : EuclideanPoint 4 → ℍ, IsQuaternionMeromorphic k f univ ∧ ∀ i,
      IsQuaternionPole k f (a i) (m i) ∧ ∃ r > 0, ∃ h : EuclideanPoint 4 → ℍ,
        ContDiffOn ℝ ∞ h (euclideanBall (a i) r) ∧
        EqOn (quaternionDirac^[k] h) 0 (euclideanBall (a i) r) ∧
        EqOn f (fun x => (∑ n ∈ Finset.range (m i), ∑ s ∈ Finset.range k, ∑ l : Fin n → Fin 3,
          ((x 0 - a i 0) ^ s / (s.factorial : ℝ)) • (quaternionOuterFunction l (x - a i) * b i n s l)) +
            h x) (euclideanBall (a i) r) :=
  exists_quaternionMeromorphic_principalPart ha hacc hm b hG

/-- **[Bra76b, Definition 7.1], p. 147**: the first term of the second series of Laurent's
expansion round the origin is `(x̄/ρ⁴) b₀^{(0)}`, and `b₀^{(0)}` is the residue `Res(0)`. -/
theorem definition_7_1 (k : ℕ) (f : EuclideanPoint 4 → ℍ) (ρ : ℝ) (x : EuclideanPoint 4) :
    -quaternionSecondSeriesTerm k f 0 ρ 0 0 x =
      (euclideanNormSq x ^ 2)⁻¹ • (star (quaternionPoint x) * quaternionResidue k f 0 ρ) :=
  neg_quaternionSecondSeriesTerm_zero_zero k f ρ x

/-- **[Bra76b, Theorem 7.1], p. 147**: if `0` is an isolated non-left-`(k)`-monogenic point of `f`,
then `Res(0) = (1/ω₄) ∫_{∂B} dσ_u ∑_{j<k} ((−u₀)ʲ/j!) Dʲf(u)`, on every sphere `∂B` round `0` in
which `f` is left-`(k)`-monogenic near. -/
theorem theorem_7_1 {k : ℕ} {f : EuclideanPoint 4 → ℍ} (h : IsQuaternionIsolatedPoint k f 0) :
    ∃ R > 0, ∀ ρ ρ', 0 < ρ → ρ < R → 0 < ρ' → ρ' < R →
      quaternionResidue k f 0 ρ = (2 * Real.pi ^ 2)⁻¹ • quaternionBallFlux 0 ρ' (fun _ => 1)
        fun u => ∑ j ∈ Finset.range k, ((-u 0) ^ j / j.factorial) • (quaternionDirac^[j] f) u :=
  have ⟨R, hR⟩ := h.2
  ⟨R, hR.1, fun _ _ hρ hρR hρ' hρ'R => quaternionResidue_eq_of_monogenicNear hR hρ hρR hρ' hρ'R⟩

/-- **[Bra76b, Theorem 7.2], p. 148**: if `0` is a left-`(k)`-pole of the first order of `f`, then
`Res(0) = lim_{x→0} (ρ_x² · x · f(x))`. -/
theorem theorem_7_2 {k : ℕ} (hk : 0 < k) {f : EuclideanPoint 4 → ℍ}
    (hp : IsQuaternionPole k f 0 1) :
    ∃ R > 0, ∀ ρ, 0 < ρ → ρ < R → Tendsto (fun x => euclideanNormSq x • (quaternionPoint x * f x))
      (𝓝[≠] 0) (𝓝 (quaternionResidue k f 0 ρ)) :=
  tendsto_quaternionResidue hk hp

/-- **[Bra76b, Theorem 7.3], p. 148**: let `S` be a compact manifold-with-boundary in `Ω`, `f`
left-`(k)`-monogenic in `Ω ∖ {a₁, …, a_t}` with `{a₁, …, a_t} ⊂ S̊`; then
`∫_{∂S} dσ_x ∑_{j<k} ((−x₀)ʲ/j!) Dʲf(x) = ω₄ ∑_s Res(a_s)`. -/
theorem theorem_7_3 {k : ℕ} {ι : Type*} (s : Finset ι) {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R)
    {a : ι → EuclideanPoint 4} (ha : InjOn a s) (hin : ∀ j ∈ s, a j ∈ euclideanBall c R)
    {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R \ a '' s ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    ∀ᶠ ρ in 𝓝[>] 0, quaternionBallFlux c R (fun _ => 1)
      (fun x => ∑ j ∈ Finset.range k, ((-x 0) ^ j / j.factorial) • (quaternionDirac^[j] f) x) =
        (2 * Real.pi ^ 2) • ∑ j ∈ s, quaternionResidue k f (a j) ρ :=
  quaternionBallFlux_eq_sum_quaternionResidue s hR ha hin hU hsub hf hD

/-- **[Bra76b, Theorem 6.1], p. 146**: let `f` be left-`(k)`-monogenic in `Ω ∖ {0}`; if
`|Dʲf(x)| ≤ Mⱼ`, `j = 0, 1, …, k − 1`, for all `x` with `0 < |x| < R`, then `0` is a removable
non-left-`(k)`-monogenic point: some `h`, equal to `f` on `Ω ∖ {0}`, is left-`(k)`-monogenic in `Ω`
[Bra76b, Definition 6.1]. -/
theorem theorem_6_1 {k : ℕ} {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanPoint 4) ∈ Ω) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ k f (Ω \ {0}) ∧ EqOn (quaternionDirac^[k] f) 0 (Ω \ {0})) {R : ℝ} (hR : 0 < R)
    {M : ℕ → ℝ} (hbd : ∀ j < k, ∀ x, x ≠ 0 → euclideanNorm x < R → ‖(quaternionDirac^[j] f) x‖ ≤ M j) :
    ∃ h : EuclideanPoint 4 → ℍ, (ContDiffOn ℝ k h Ω ∧ EqOn (quaternionDirac^[k] h) 0 Ω) ∧
      EqOn h f (Ω \ {0}) :=
  have ⟨h, h1, h2, h3⟩ := exists_quaternionDirac_iterate_extension_of_bounded hΩ h0 k
    (contDiffOn_of_quaternionDirac_iterate_eqOn_zero (hΩ.sdiff isClosed_singleton) hf.1 hf.2) hf.2 hR hbd
  ⟨h, ⟨h1.of_le (by exact_mod_cast le_top), h3⟩, h2⟩

end CliffordAnalysis.Bra76b
