/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.SignumTestConverse
public import ClassicalAnalysis.RadialDistribution.RadialPowerResidueLaplacianIterate
public import CliffordAnalysis.Distribution.Basic
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# [Bra19]: Radial and angular derivatives of distributions

F. Brackx, "Radial and angular derivatives of distributions," in S. Bernstein (ed.), *Topics in
Clifford Analysis*, Trends in Mathematics, Birkhäuser, 2019, 141–171; read in the author's
preprint of 2018-09-04 (23 pages); the pages cited are the preprint's, the printed pages not
being at hand.

The paper's results of §§1 and 3 the library proves, each stated as the paper states it and proved by
one declaration of the library.  The paper's setting is `ℝ^m` with `x = rω`, `r = |x|`,
`ω = x/|x| ∈ S^{m−1}`, scalar-valued distributions `T ∈ D′(ℝ^m)`, and the space
`Ω(ℝ^m; ℝ^m) = {ωφ : φ ∈ D(ℝ^m)}` of p. 4.  The library's is the same: test functions
`𝓓(euclideanOpens m, ℝ)` on `EuclideanPoint m`, `ωφ` being `signumMul φ` (by `signumLinear m` on
test functions) and `Ω` the image `signumTestSpace m` of `φ ↦ ωφ`, with `D(ℝ^m) ≃ Ω`
(`signumEquiv hm`, `m ≥ 1`); a signumdistribution is a functional on `Ω`
(`SignumDistribution m`), the signumdistribution `T^∨` associated to a distribution `T` is
`toSignum hm T`, and the distribution `ˢU^∧` associated to a signumdistribution `ˢU` is
`ofSignum hm ˢU`.  The delta distribution `⟨δ, φ⟩ = φ(0)` is `deltaLinear m`.  The spherical
mean `Σ⁰[φ](r) = (1/a_m) ∫_{S^{m−1}} φ(rω) dS_ω` of p. 2 is
`((sphereMeasure m).real univ)⁻¹ * sphereIntegralRadial m φ r`, the area `a_m` of `S^{m−1}` being
`(sphereMeasure m).real univ`.

Where the formal statement departs from the paper:

* the pairings `⟨δ(r), Σ⁰[φ](r)⟩` and `⟨−∂_r^{2ℓ+1}δ(r), Σ⁰[φ](r)⟩` with the delta distribution on
  the real line, of (2) and p. 2, are written out as `Σ⁰[φ](0)` and `{∂_r^{2ℓ+1}Σ⁰[φ](r)}|_{r=0}`;
  (2) is stated for `m ≥ 1`, where `a_m > 0`;
* distributions and signumdistributions are real linear functionals, a signumdistribution an
  element of the type `SignumDistribution m`; the topology of `V` induced by `D(ℝ × S^{m−1})`, its
  seminorms read through the extension `(r, v) ↦ φ(rv)` on `ℝ × ℝ^m`, is that of `D(ℝ^m)`
  (`isBoundedOnV_iff_continuous`, `ClassicalAnalysis/RadialDistribution/SphericalTestTopology.lean`),
  and boundedness on `Ω` is not carried by the type;
* the spherical representations `T(r, ω) ∈ D′(ℝ × S^{m−1})` of a distribution and the restriction
  `Ũ ∈ W′` of p. 4 are not built: `T^∨` is defined by (6), so (6) holds by definition, and
  Proposition 1 is stated as the uniqueness the paper reads off (6): a signumdistribution `ˢS`
  with `⟨ˢS, ωφ⟩ = −⟨T, φ⟩` for all `φ` is `T^∨`, the paper's proof through two spherical
  representations not being followed;
* the one-to-one correspondence between `D(ℝ^m)` and `Ω(ℝ^m; ℝ^m)` of pp. 4–5 is stated as the
  injectivity of `φ ↦ ωφ` on test functions, for `m ≥ 1`;
* in Example 1, `δ^∨` is `toSignum` of `δ`, not the signumdistribution induced by the spherical
  representation `Σ⁰[Ξ(r, ω)]|_{r=0}` of `δ`, which by Proposition 1 it equals in the paper; (8)
  is stated with `⟨δ, φ⟩ = φ(0)` written out;
* Lemma 1 (p. 2): the direction from `D(ℝ^m)` to `V` is `sphericalTest_even` and
  `exists_isHomogeneous_iteratedDeriv_sphericalTest`, stated for all `v ∈ ℝ^m`; the converse,
  which the paper takes from Helgason, is `lemma_1`, a test function on `ℝ × S^{m−1}` read as a
  smooth function on `ℝ × ℝ^m` taken on the Euclidean sphere `|ω| = 1`;
* not restated: the formulas (1) and (3)–(5) and the
  spherical representations of §1; and §§4–8: Definitions 1–12, Propositions 2–4, Examples 2–5,
  Remarks 1–12 and the formulas (9)–(13), on the radial and angular derivatives and products of
  distributions and signumdistributions, none of which the library builds.

This file is [Bra19]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis.Bra19

/-! ### §1: the spherical mean -/

/-- **[Bra19, (2)], p. 2**: `φ(0) = ⟨δ(x), φ(x)⟩ = ⟨δ(r), Σ⁰[φ](r)⟩ = Σ⁰[φ](0)`, with the spherical
mean `Σ⁰[φ](r) = (1/a_m) ∫_{S^{m−1}} φ(rω) dS_ω`. -/
theorem equation_2 {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    deltaLinear m φ = ((sphereMeasure m).real Set.univ)⁻¹ * sphereIntegralRadial m φ 0 := by
  rw [sphereIntegralRadial_zero, inv_mul_cancel_left₀ (sphereMeasure_real_univ_pos hm).ne']
  rfl

/-- **[Bra19, §1], p. 2**: the spherical mean `Σ⁰[φ](r)` is an even function of `r`, whence its
odd order derivatives vanish at the origin: `{∂_r^{2ℓ+1}Σ⁰[φ](r)}|_{r=0} = 0`. -/
theorem section_1_odd_derivatives {m : ℕ} (φ : 𝓓(euclideanOpens m, ℝ)) (l : ℕ) :
    iteratedDeriv (2 * l + 1)
      (fun r => ((sphereMeasure m).real Set.univ)⁻¹ * sphereIntegralRadial m φ r) 0 = 0 := by
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_sphereIntegralRadial_zero_of_odd φ.contDiff (odd_two_mul_add_one l), mul_zero]

/-- **[Bra19, Lemma 1], p. 2**, the direction from `V` to `D(ℝ^m)`, after Helgason: every
`φ(r, ω) ∈ D(ℝ × S^{m−1})` that is even, `φ(−r, −ω) = φ(r, ω)`, and has
`{∂_rⁿφ(r, ω)}|_{r=0}` a homogeneous polynomial of degree `n` in `(ω₁, …, ω_m)` for every
`n ∈ ℕ` is `φ̃(r, ω) = φ(rω)` for a test function `φ(x) ∈ D(ℝ^m)`; `S^{m−1}` is the Euclidean
unit sphere `|ω| = 1`. -/
theorem lemma_1 {m : ℕ} {ψ : ℝ × EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hsupp : ∃ R : ℝ, ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → R < |r| →
      ψ (r, w) = 0)
    (heven : ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → ψ (-r, -w) = ψ (r, w))
    (hhom : ∀ n : ℕ, ∃ P : MvPolynomial (Fin m) ℝ, P.IsHomogeneous n ∧
      ∀ w : EuclideanPoint m, euclideanNorm w = 1 →
        iteratedDeriv n (fun r : ℝ => ψ (r, w)) 0 = MvPolynomial.eval w P) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → φ (r • w) = ψ (r, w) :=
  exists_contDiff_hasCompactSupport_smul_eq_of_isHomogeneous hψ hsupp heven hhom

/-! ### §3: signumdistributions -/

/-- **[Bra19, §3], pp. 4–5**: by definition there is a one-to-one correspondence between the
spaces `D(ℝ^m)` and `Ω(ℝ^m; ℝ^m)`: `φ ↦ ωφ` is one-to-one on test functions. -/
theorem section_3_correspondence {m : ℕ} (hm : 0 < m) : Function.Injective (signumLinear m) :=
  signumLinear_injective hm

/-- **[Bra19, (6)], p. 5**: the signumdistribution `T^∨` associated to the distribution `T`
satisfies `⟨T^∨, ωφ⟩ = −⟨T, φ⟩` for all test functions `φ ∈ D(ℝ^m)`. -/
theorem equation_6 {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : toSignum hm T (signumEquiv hm φ) = -T φ :=
  toSignum_apply hm T φ

/-- **[Bra19, (7)], p. 5**: the distribution `ˢS^∧` associated to the signumdistribution `ˢS`
satisfies `⟨ˢS, ωφ⟩ = −⟨ˢS^∧, φ⟩`. -/
theorem equation_7 {m : ℕ} (hm : 0 < m) (S : SignumDistribution m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : S (signumEquiv hm φ) = -ofSignum hm S φ := by
  rw [ofSignum_apply, neg_neg]

/-- **[Bra19, §3], p. 5**: for a signumdistribution `ˢU` the associated distribution `ˢU^∧` is
given by `⟨ˢU^∧, φ⟩ = −⟨ˢU, ωφ⟩` for all `φ ∈ D(ℝ^m)`. -/
theorem wedge_apply {m : ℕ} (hm : 0 < m) (U : SignumDistribution m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : ofSignum hm U φ = -U (signumEquiv hm φ) :=
  ofSignum_apply hm U φ

/-- **[Bra19, §3], p. 5**: `T^{∨∧} = T`. -/
theorem vee_wedge {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    ofSignum hm (toSignum hm T) = T :=
  ofSignum_toSignum hm T

/-- **[Bra19, §3], p. 5**: `ˢS^{∧∨} = ˢS`. -/
theorem wedge_vee {m : ℕ} (hm : 0 < m) (S : SignumDistribution m) :
    toSignum hm (ofSignum hm S) = S :=
  toSignum_ofSignum hm S

/-- **[Bra19, Proposition 1], p. 5**: given the distribution `T`, its associated
signumdistribution `T^∨` is uniquely determined: a signumdistribution `ˢS` with
`⟨ˢS, ωφ⟩ = −⟨T, φ⟩` for all `φ` is `T^∨`. -/
theorem proposition_1 {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    {S : SignumDistribution m} (hS : ∀ φ, S (signumEquiv hm φ) = -T φ) : S = toSignum hm T :=
  eq_toSignum_of_forall hm T hS

/-- **[Bra19, Example 1, (8)], p. 6**: the signumdistribution `δ^∨` associated to the delta
distribution satisfies `⟨δ^∨, ωφ⟩ = −⟨δ, φ⟩ = −φ(0)` for all test functions `φ ∈ D(ℝ^m)`. -/
theorem example_1 {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    toSignum hm (deltaLinear m) (signumEquiv hm φ) = -φ 0 :=
  toSignum_delta_apply hm φ

end CliffordAnalysis.Bra19
