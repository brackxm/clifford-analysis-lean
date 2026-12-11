/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.SphericalCoordinateActions
public import CliffordAnalysis.Distribution.SphericalCoordinateOperators
public import CliffordAnalysis.Distribution.DeltaRadialQuotients
public import ClassicalAnalysis.RadialDistribution.SignumTestConverse
public import CliffordAnalysis.Distribution.SignumContinuity
public import CliffordAnalysis.Distribution.DeltaCoordinateQuotients

/-!
# [Bra18]: Distributions: a spherical co-ordinates approach

F. Brackx, "Distributions: a spherical co-ordinates approach," arXiv:1801.07393, read in the version
of 2020-03-05 (60 pages, page numbers as printed); the systematic treatment of [Bra19], and the
source of the uniqueness conditions [Bra24a, §6] recalls. Its statements: Lemmas 1–3,
Definitions 1–17, Propositions 1–11, Corollaries 1–3, Remarks 1–20, Examples 1–26, the displays
(1)–(11) and Tables 1–2; its sections: §1 introduction, spherical representations (pp. 2–4); §2
signumdistributions (pp. 5–7); §3 division by `x` (pp. 8–9); §4 the Dirac operator in spherical
co-ordinates (pp. 10–15); §5 the Laplace operator (pp. 16–20); §6 radial and angular derivatives
(pp. 21–23); §7 actions on signumdistributions (pp. 24–29); §8 composite actions (pp. 30–33); §9
division by `r` (pp. 34–44); §10 the `F`-operator (pp. 45–46); §11 division by `r²` (pp. 47–50);
§12 the operators `xⱼ`, `ωⱼ` (pp. 51–52); §13 cartesian derivatives of signumdistributions
(pp. 53–55); Tables 1–2 (pp. 56–57); §14 `∂_{ωⱼ}` (pp. 57–58); §15 conclusion (p. 59).

The setting is the library's reading of [Bra24a], which [Bra18] precedes
(`Literature/Brackx2024CliffordDistributionsRevisited.lean`): test functions `φ ∈ D(ℝ^m)` are
`𝓓(euclideanOpens m, ℝ)`; a distribution is an `ℝ`-linear functional with values in
`ℂ ⊗ ℝ_{0,m}` (`CliffordDist m`), the paper's scalar distributions being the scalar ones; a
signumdistribution is stored as its pairing `φ ↦ ⟨ˢU, ωφ⟩` (`CliffordSignum m`), `T^∨ = ωT` and
`ˢU^∧ = (−ω)ˢU` being `vee`, `wedge`; `x`, `∂`, `E`, `Γ`, `Δ`, `r²`, `xⱼ`, `∂ⱼ` are `vecMulD`,
`diracD`, `eulerD`, `gammaD`, `lapD`, `normSqMulD`, `coordMulD j`, `coordDerivD j`; `δ`, `∂ᵏδ` are
`deltaD m`, `diracDeltaPow m k`; `T_λ = r^λ`, `U_λ = ωr^λ` and their signum-partners are `distT`,
`distU`, `signumT`, `signumU`, so that `1 = T₀`, `r = T₁`, `x = U₁`, `ω = U₀`, `1/r^m = T_{−m}`,
`x/r^m = U_{1−m}`. The spherical representations of §1 are in
`ClassicalAnalysis/RadialDistribution/SphericalRepresentation.lean`: test functions on
`ℝ × S^{m−1}` read as smooth functions on `ℝ × ℝ^m` (`polarSmooth`), `V` the image of
`φ ↦ φ̃ = φ(rω)` (`polarTest`).

**`∂_rT`.** The paper defines the radial derivative three ways, and the library has each: on a
spherical representation, `⟨∂_rT, Ξ⟩ = −⟨T, ∂_rΞ⟩` (5), a distribution in its own right that
depends on the representation (`sphericalRepDeriv`); the even orders of `δ` by (3), through the
spherical mean (`radialSecondPowDelta`); and for every `T` through the cartesian operators,
`[∂_rT] = [x⁻¹ET]^∨` (Definition 4, `radialDerivD`), with `(ω∂_r)T = [−x⁻¹ET]` (Definition 1),
`∂_r²T = [r⁻²E(E − 1)T]`, `r⁻¹∂_rT = [r⁻²ET]` (Proposition 4). On `δ` they agree with each other
and with [BSV17], whose values are the unique solutions of its relations
(`Literature/BrackxEtAl2017RadialDerivativeDelta.lean`): (3) is [BSV17]'s
`(m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!)Δᵏδ` (`equation_3_relations`), and the continuous radial
members of the right degree of the classes of Proposition 4 and Definitions 1, 4 are [BSV17]'s
`½(m + 1)Δδ`, `−½Δδ`, `∂δ` and `−ω∂δ` (`remark_3_delta_unique`, `example_4_unique`,
`example_9_unique`).

Where the formal statement departs from the paper:

* an action the paper describes as an equivalence class (a division by `x`, `r` or `r²`: `x⁻¹`,
  `r⁻¹`, `r⁻²`, `ω∂_r`, `r⁻¹∂_ω`, `∂_r`, `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*`, `D`, `Z`, `F` and `dⱼ` on
  distributions, `∂`, `Δ`, `∂ⱼ` on signumdistributions) is a set, the class of all solutions, and a
  formula `P X = Y` for it is stated as `Y ∈ P X`; "for arbitrary constants" is `∀ c`;
* "uniquely determined" is read, as in [Bra24a, §6], on the class as the paper parametrizes it,
  `S + δc` (Lemma 2) or `S + δc + Σⱼ∂ⱼδcⱼ` (§11), and, where it holds, on the full class for its
  continuous members (`IsContinuousD`); on the full class, Lemma 2, Example 2, Proposition 7 and
  the homogeneous case of Remark 3 fail for `m ≥ 2` (Errata);
* signumdistributions are read through their pairing on `Ω ≅ D(ℝ^m)`, any linear functional;
  the topology of `V` induced by `D(ℝ × S^{m−1})` is built, its seminorms read through the extension
  `(r, v) ↦ φ(rv)` of `φ̃` to `ℝ × ℝ^m` and "bounded" as bounded on the bounded sets, so on each
  `{supp φ ⊆ |x| ≤ R}` by finitely many seminorms (`IsBoundedOnV`); `W = ωV` carries it through
  `ωΞ ↦ Ξ` (`IsSignumDistribution`); radiality is read infinitesimally (`L_{jk}T = 0`, `IsRadialD`) and signum-radiality
  (Definition 14) through the spherical Dirac operator, `ΓT = (m − 1)T` (`IsSignumRadialD`), so that
  Proposition 8 (i) holds by that reading and is stated with `∂_ωT = (m − 1)ωT`;
* the "angular" distributions of Case 2 (§4) are read as the homogeneous ones of degree `0`,
  `ET = 0`; the scalar distribution `x` of Examples 11, 13, 17, 19 is `U₁`, `r` is `T₁`, `ω` is
  `U₀`, the powers `x^{2ℓ+1}` of Example 19 are `(−1)^ℓ U_{2ℓ+1}`;
* the spherical representations of §1 and Example 1 are functionals on the smooth functions on
  `ℝ × ℝ^m`, read on the sphere; their topology is not built; Proposition 1 is stated as the
  uniqueness the paper reads off (6);
* the spherical operators of §§4–5 on functions (`ω∂_r`, `r⁻¹∂_ω`, `∂_{ωⱼ}`, `Γ`, `Δ*` and their
  products) are stated on smooth functions on `ℝ^m ∖ {0}` and in polar and spherical co-ordinates
  for `m = 2, 3` (`Distribution/SphericalCoordinateOperators.lean`), as in
  `Literature/Brackx2024CalculusDeltaDistribution.lean`, which repeats §§4–5 as its §8;
* the "entanglement conditions" (11), Remark 1, Remark 2 and Examples 3, 6, 18 are read on chosen
  representatives: the representatives add up to the known distribution if and only if the
  constants satisfy the printed condition;
* the components `(−xⱼ/r²)` of `x⁻¹ = −x/r²` (Example 16, pp. 37–38) are read as in `dⱼ`
  (Definition 16): `(−xⱼ/r²)T` is the class of `−xⱼB` over `r²B = T`, and a printed value is stated
  for one `B`, written out; Lemma 3, `r³∂_r³ = E(E − 1)(E − 2)` and Proposition 3 are stated on the
  smooth functions off the origin, `∂_{θ_{jk}}` being the derivative along the rotation in the
  `(xⱼ, xₖ)`-plane, and `Δ* = ∂_θ²` (`m = 2`) as the derivative along it of `L₁₂f = ∂_θf`;
  Example 22 (i) and the vector half of Example 23 at `λ = 1`, through `T_λ`, `U_λ`.

Not stated: §1's physics reading (1) of `δ` and the formal derivation (3)–(4) by the chain rule in
`r` (the distribution (3) defines is stated, and (4)'s vanishing); Remarks 4 and 9 and the two
commutative diagrams of the cross-pairs before Definition 7 (comments on notation); Tables 1–2
(lists of the signum-pairs and cross-pairs, each stated where it is used); the dimension `m = 3`
formula `Δ* = ∂_θ² + (1/tan θ)∂_θ + (1/sin²θ)∂_φ²` (p. 16), which needs the second derivatives in
spherical co-ordinates (the library has `∂_θ`, `∂_φ` at a point only); Remark 17 (how products of
the `ωⱼ` are to be grouped, which the types of the classes `ωⱼT`, `ωⱼˢU` carry); Example 24's
`dⱼˢ1` and the class `∂ⱼω` of `ω` read as a signumdistribution (beyond `∂ⱼU₀`); Remark 18 (an
integration by parts for `C¹` functions, whose product with a test function is no test function);
Remark 20 (it defines `−ω∂_{ωⱼ}` through a diagram); §15's heuristic argument.

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [Bra18]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis
open scoped Distributions ContDiff

namespace CliffordAnalysis.Bra18

/-! ### §1: spherical representations (pp. 2–4) -/

/-- **[Bra18, (2)], p. 2**: `φ(0) = ⟨δ(x), φ(x)⟩ = ⟨δ(r), Σ⁰[φ](r)⟩ = Σ⁰[φ](0)`, the
pairing with `δ(r)` written out. -/
theorem equation_2 {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    deltaD m φ = ((sphericalMean m φ 0 : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  deltaD_apply_eq_sphericalMean hm φ

/-- **[Bra18, (3)], p. 2**: the even order radial derivatives of `δ`,
`⟨∂_r^{2ℓ}δ, φ⟩ = m(m + 1)⋯(m + 2ℓ − 1)/(2ℓ)! ⟨δ^{(2ℓ)}(r), Σ⁰[φ](r)⟩`, the pairing with
`δ^{(2ℓ)}(r)` written out as `{∂_r^{2ℓ}Σ⁰[φ]}_{r=0}`. -/
theorem equation_3 {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    radialSecondPowDelta m l φ =
      (((∏ i ∈ Finset.range (2 * l), ((m : ℝ) + i)) / (2 * l).factorial *
        iteratedDeriv (2 * l) (sphericalMean m φ) 0 : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  radialSecondPowDelta_apply_sphericalMean hm l φ

/-- **[Bra18, (3)], p. 2**, "which can serve as the definition of the even order derivatives with
respect to `r` of the delta-distribution": (3) defines one distribution, `∂_r^{2ℓ}δ`. -/
theorem equation_3_definition {m : ℕ} (hm : 0 < m) (l : ℕ) (T : CliffordDist m) :
    (∀ φ : 𝓓(euclideanOpens m, ℝ), T φ =
      (((∏ i ∈ Finset.range (2 * l), ((m : ℝ) + i)) / (2 * l).factorial *
        iteratedDeriv (2 * l) (sphericalMean m φ) 0 : ℝ) : ℂ) • (1 : ComplexClifford m)) ↔
      T = radialSecondPowDelta m l :=
  ⟨fun h => LinearMap.ext fun φ => (h φ).trans (radialSecondPowDelta_apply_sphericalMean hm l φ).symm,
    fun h φ => h ▸ radialSecondPowDelta_apply_sphericalMean hm l φ⟩

/-- **[Bra18, (3)] and [BSV17, Corollary 1] agree**: the distribution (3) defines is
`(m + 1)(m + 3)⋯(m + 2ℓ − 1)/(2^ℓ ℓ!) Δ^ℓδ`, the value of `∂_r^{2ℓ}δ` that the relations of [BSV17]
force (`ClassicalAnalysis/RadialDistribution/RadialDeltaRelations.lean`), a real distribution. -/
theorem equation_3_relations {m : ℕ} {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) (l : ℕ) :
    radialSecondPowDelta m l = realScalarD (P l) :=
  radialSecondPowDelta_eq_of_relations h₀ h₁ h₂ l

/-- **[Bra18, (3)]**, the value: `∂_r^{2ℓ}δ = (m + 1)(m + 3)⋯(m + 2ℓ − 1)/(2^ℓ ℓ!) Δ^ℓδ`. -/
theorem equation_3_value {m : ℕ} (l : ℕ) :
    radialSecondPowDelta m l = realScalarD ((1 / (2 ^ l * (l.factorial : ℝ)) *
      ∏ j ∈ Finset.range l, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[l] (deltaLinear m)) :=
  radialSecondPowDelta_eq_realScalarD l

/-- **[Bra18, (4)], p. 2**: (4) "makes no sense since the spherical mean `Σ⁰[φ](r)` is an even
function of `r`, whence its odd order derivatives vanish at the origin":
`{∂_r^{2ℓ+1}Σ⁰[φ](r)}|_{r=0} = 0`. -/
theorem equation_4 {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) (l : ℕ) :
    iteratedDeriv (2 * l + 1) (sphericalMean m φ) 0 = 0 :=
  (sphericalMean_taylor hm φ.contDiff φ.hasCompactSupport).2.2.2.1 _ (odd_two_mul_add_one l)

/-- **[Bra18, Lemma 1], p. 3** (after Helgason), the direction from `V` to `D(ℝ^m)`: an even
`φ(r, ω) ∈ D(ℝ × S^{m−1})` with `{∂_rⁿφ(r, ω)}|_{r=0}` a homogeneous polynomial of degree `n` in
`(ω₁, …, ω_m)` for every `n` is `φ̃(r, ω) = φ(rω)` for a `φ ∈ D(ℝ^m)`; `S^{m−1}` is the Euclidean
unit sphere. -/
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

/-- **[Bra18, Lemma 1], p. 3**, the direction from `D(ℝ^m)` to `V`: `φ̃(r, ω) = φ(rω)` is even. -/
theorem lemma_1_even {m : ℕ} (φ : EuclideanPoint m → ℝ) (r : ℝ) (v : EuclideanPoint m) :
    φ ((-r) • (-v)) = φ (r • v) :=
  sphericalTest_even φ r v

/-- **[Bra18, Lemma 1], p. 3**, the direction from `D(ℝ^m)` to `V`: `{∂_rⁿφ(rω)}|_{r=0}` is a
homogeneous polynomial of degree `n`. -/
theorem lemma_1_homogeneous {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    ∃ P : MvPolynomial (Fin m) ℝ, P.IsHomogeneous n ∧
      ∀ v : EuclideanPoint m, iteratedDeriv n (fun s : ℝ => φ (s • v)) 0 = MvPolynomial.eval v P :=
  exists_isHomogeneous_iteratedDeriv_sphericalTest hφ n

/-- **[Bra18, §1], p. 3**: a spherical representation of `T` is an extension of `T̃ ∈ V′` to the
test functions on `ℝ × S^{m−1}`: `⟨T, φ̃⟩ = ⟨T, φ⟩`. -/
theorem section_1_spherical_representation {m : ℕ} (R : polarSmooth m →ₗ[ℝ] ℝ)
    (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    IsSphericalRep R T ↔ ∀ φ, R (polarTest m φ) = T φ :=
  Iff.rfl

/-- **[Bra18, (5)], p. 3**: on a spherical representation the radial derivative is the
distributional one, `⟨∂_rT, Ξ⟩ = −⟨T, ∂_rΞ⟩`. -/
theorem equation_5 {m : ℕ} (R : polarSmooth m →ₗ[ℝ] ℝ) (Ξ : polarSmooth m) :
    sphericalRepDeriv 1 R Ξ = -R (polarRadialDeriv m 1 Ξ) :=
  sphericalRepDeriv_one_apply R Ξ

/-- **[Bra18, §1], p. 4**: for two spherical representations of the same distribution "we are
stuck with `−⟨T₁, ∂_rφ̃⟩ ≠ −⟨T₂, ∂_rφ̃⟩`": for `δ`, Example 1's representation and the evaluation at
`(0, e₁)` (`m ≥ 1`). -/
theorem section_1_p4 {m : ℕ} (hm : 0 < m) :
    ∃ R₁ R₂ : polarSmooth m →ₗ[ℝ] ℝ, IsSphericalRep R₁ (deltaLinear m) ∧
      IsSphericalRep R₂ (deltaLinear m) ∧ ∃ φ : 𝓓(euclideanOpens m, ℝ),
        sphericalRepDeriv 1 R₁ (polarTest m φ) ≠ sphericalRepDeriv 1 R₂ (polarTest m φ) :=
  exists_sphericalRepDeriv_one_ne hm

/-- **[Bra18, §1], p. 4**: the even order radial derivatives of Example 1's representation of `δ`
on `V`, a distribution on `ℝ^m` in its own right: `⟨∂_r^{2ℓ}T, φ̃⟩ = Δ^ℓφ(0)/C(ℓ)`,
`C(ℓ) = 2^{2ℓ}ℓ!/(2ℓ)! · Γ(m/2 + ℓ)/Γ(m/2)`; at `ℓ = 1` it is `(1/m)Δδ`, not the `½(m + 1)Δδ` of
(3). -/
theorem section_1_p4_even {m : ℕ} (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    sphericalRepDeriv (2 * l) (deltaSphericalRep m) (polarTest m φ) =
      (hessianTrace^[l] ⇑φ) 0 / sphericalMeanCoeff m l :=
  sphericalRepDeriv_two_mul_deltaSphericalRep_polarTest hm l φ

/-- **[Bra18, §1], p. 3**: the one-to-one correspondence `φ ↔ φ̃` between `D(ℝ^m)` and `V`, with
the topology induced by `D(ℝ × S^{m−1})`, translates into one between the distributions and the
bounded linear functionals on `V`: a linear functional on `D(ℝ^m)` is continuous iff it is bounded
through `V` (`m ≥ 1`). -/
theorem section_1_V_dual {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    Continuous T ↔ IsBoundedOnV T :=
  (isBoundedOnV_iff_continuous hm).symm

/-! ### §2: signumdistributions (pp. 5–7) -/

/-- **[Bra18, §2], p. 5**: `ˢU`, with `⟨ˢU, ωφ⟩ = ⟨Ũ, ωφ̃⟩` for a bounded `Ũ ∈ W′`, is a bounded linear
functional on `Ω`, a signumdistribution; for `m ≥ 1` exactly when its associated distribution is
continuous. -/
theorem section_2_signumdistribution {m : ℕ} (hm : 0 < m) (S : CliffordSignum m) :
    IsSignumDistribution S ↔ IsContinuousD (wedge S) :=
  isSignumDistribution_iff_wedge hm

/-- **[Bra18, (6)], p. 6**: for a distribution `T`, `T^∨` is a signumdistribution (`m ≥ 1`). -/
theorem section_2_vee_signumdistribution {m : ℕ} (hm : 0 < m) {T : CliffordDist m}
    (hT : IsContinuousD T) : IsSignumDistribution (vee T) :=
  (isSignumDistribution_vee hm).2 hT

/-- **[Bra18, §2], p. 5**: a signumdistribution is a functional on
`Ω(ℝ^m; ℝ^m) = {ωφ : φ ∈ D(ℝ^m)}`, in one-to-one correspondence with `D(ℝ^m)`; the library stores it
as `φ ↦ ⟨ˢU, ωφ⟩`, and `ˢU.onOmega` is the functional on `Ω` itself. -/
theorem section_2_omega {m : ℕ} (hm : 0 < m) (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    S.onOmega hm (signumEquiv hm φ) = S φ :=
  CliffordSignum.onOmega_apply hm S φ

/-- **[Bra18, (6)], p. 6**: the signumdistribution `T^∨` associated to `T`,
`⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
theorem equation_6 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : vee T φ = -T φ :=
  vee_apply T φ

/-- **[Bra18, (7)], p. 6**: the distribution `ˢS^∧` associated to `ˢS`,
`⟨ˢS, ωφ⟩ = −⟨ˢS^∧, φ⟩`. -/
theorem equation_7 {m : ℕ} (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    wedge S φ = -S φ :=
  wedge_apply S φ

/-- **[Bra18, §2], p. 6**: `T^{∨∧} = T`. -/
theorem section_2_wedge_vee {m : ℕ} (T : CliffordDist m) : wedge (vee T) = T :=
  wedge_vee T

/-- **[Bra18, §2], p. 6**: `ˢS^{∧∨} = ˢS`. -/
theorem section_2_vee_wedge {m : ℕ} (S : CliffordSignum m) : vee (wedge S) = S :=
  vee_wedge S

/-- **[Bra18, Proposition 1], p. 6**: given `T`, its associated
signumdistribution `T^∨` is uniquely determined: a signumdistribution with `⟨ˢS, ωφ⟩ = −⟨T, φ⟩` is
`T^∨`. -/
theorem proposition_1 {m : ℕ} {T : CliffordDist m} {S : CliffordSignum m} (h : ∀ φ, S φ = -T φ) : S =
    vee T :=
  eq_vee_of_forall h

/-- **[Bra18, Example 1], pp. 6–7**: `⟨T, Ξ⟩ = Σ⁰[Ξ(r, ω)]|_{r=0}` is a spherical representation of
`δ`. -/
theorem example_1 {m : ℕ} (hm : 0 < m) : IsSphericalRep (deltaSphericalRep m) (deltaLinear m) :=
  isSphericalRep_deltaSphericalRep hm

/-- **[Bra18, (8)], p. 7**: `⟨δ^∨, ωφ⟩ = −⟨δ, φ⟩`. -/
theorem equation_8 {m : ℕ} (φ : 𝓓(euclideanOpens m, ℝ)) : vee (deltaD m) φ = -deltaD m φ :=
  vee_apply _ φ

/-! ### §3: division by the vector variable `x` (pp. 8–9) -/

/-- **[Bra18, Lemma 2], p. 8, the true half**: with `S`, every `S + δc` solves `xS = T`
(`xδ = 0`); the converse half is false for `m ≥ 2` (`lemma_2_printed`). -/
theorem lemma_2 {m : ℕ} {S T : CliffordDist m} (h : S ∈ divX T) (c : ComplexClifford m) : S + rmulD
    c (deltaD m) ∈ divX T :=
  add_deltaD_mem_divX h c

/-- **[Bra18, §3], p. 8**: `[x⁻¹T] = [S]`, the class of the distributions `S` with `xS = T`. -/
theorem section_3_notation {m : ℕ} (T S : CliffordDist m) : S ∈ divX T ↔ vecMulD S = T :=
  Iff.rfl

/-- **[Bra18, Example 2], p. 9**: a priori `x⁻¹δ = (1/m)∂δ + δc`: every
`(1/m)∂δ + δc` solves `xS = δ`; "uniquely determined" fails on the full class
(`example_2_printed`). -/
theorem example_2 {m : ℕ} (hm : 0 < m) (c : ComplexClifford m) :
    (∏ i ∈ Finset.range 1, deltaMulCoeff m (0 + 1 - i))⁻¹ • diracDeltaPow m (0 + 1) +
      rmulD c (deltaD m) ∈ divX (diracDeltaPow m 0) :=
  add_deltaD_mem_divX (mem_divXPow_diracDeltaPow hm 1 0) c

/-! ### §4: the Dirac operator in spherical co-ordinates (pp. 10–15) -/

/-- **[Bra18, §4], p. 10**: `{x, ∂} = x∂ + ∂x = −2E − m`. -/
theorem section_4_anticommutator {m : ℕ} (T : CliffordDist m) :
    vecMulD (diracD T) + diracD (vecMulD T) = -(2 : ℂ) • eulerD T - (m : ℂ) • T :=
  vecMulD_diracD_add T

/-- **[Bra18, §4], p. 10**: `[x, ∂] = x∂ − ∂x = m − 2Γ`. -/
theorem section_4_commutator {m : ℕ} (T : CliffordDist m) :
    vecMulD (diracD T) - diracD (vecMulD T) = (m : ℂ) • T - (2 : ℂ) • gammaD T :=
  vecMulD_diracD_sub_diracD_vecMulD T

/-- **[Bra18, §4], p. 10**: `x∂ = −E − Γ`. -/
theorem section_4_vecMul_dirac {m : ℕ} (T : CliffordDist m) : vecMulD (diracD T) = -eulerD T - gammaD T :=
  vecMulD_diracD T

/-- **[Bra18, §4], p. 10**: `x·∂ = −E`. -/
theorem section_4_dot {m : ℕ} (T : CliffordDist m) : vecDotDiracD T = -eulerD T :=
  vecDotDiracD_eq T

/-- **[Bra18, §4], p. 10**: `x∧∂ = −Γ`. -/
theorem section_4_wedge {m : ℕ} (T : CliffordDist m) : vecWedgeDiracD T = -gammaD T :=
  vecWedgeDiracD_eq T

/-- **[Bra18, §4], p. 10**: `∂ = ∂_rad + ∂_ang = ω∂_r + r⁻¹∂_ω`, at a point `x ≠ 0`. -/
theorem section_4_dirac_spherical {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    diracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
      ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial f) : ℝ) :
          ℂ) • omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) +
        ((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  diracVec_eq _ _ f

/-- **[Bra18, §4], p. 11**, `m = 2`: `∂_ω = e_θ∂_θ`. -/
theorem section_4_sphDirac_two (f : (Fin 2 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∑ j, ((ClassicalAnalysis.angAt f (ClassicalAnalysis.polarTwo r θ) j : ℝ) : ℂ) •
        cliffordE (m := 2) j =
      ((ClassicalAnalysis.thetaDerivTwo f r θ : ℝ) : ℂ) •
        (((-Real.sin θ : ℝ) : ℂ) • cliffordE 0 + ((Real.cos θ : ℝ) : ℂ) • cliffordE 1) :=
  sphDirac_polarTwo f hr θ

/-- **[Bra18, §4], p. 11**, `m = 3`: `∂_ω = e_θ∂_θ + e_φ(1/sin θ)∂_φ`. -/
theorem section_4_sphDirac_three (f : (Fin 3 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    ∑ j, ((ClassicalAnalysis.angAt f (ClassicalAnalysis.sphThree r θ φ) j : ℝ) : ℂ) •
        cliffordE (m := 3) j =
      ((ClassicalAnalysis.thetaDerivThree f r θ φ : ℝ) : ℂ) •
          (((Real.cos θ * Real.cos φ : ℝ) : ℂ) • cliffordE 0 +
            ((Real.cos θ * Real.sin φ : ℝ) : ℂ) • cliffordE 1 + ((-Real.sin θ : ℝ) : ℂ) • cliffordE 2) +
        (((Real.sin θ)⁻¹ * ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) •
          (((-Real.sin φ : ℝ) : ℂ) • cliffordE 0 + ((Real.cos φ : ℝ) : ℂ) • cliffordE 1) :=
  sphDirac_sphThree f hr θ φ hs

/-- **[Bra18, §4], p. 11**: `∂_{ωᵢ}[ωᵢ] = 1 − ωᵢ²`, `∂_{ωᵢ}[ωⱼ] = −ωᵢωⱼ` (`i ≠ j`). -/
theorem section_4_ang_om {m : ℕ} (i k : Fin m) :
    (ClassicalAnalysis.puncturedFrame m).ang i ((ClassicalAnalysis.puncturedFrame m).om k) =
      (if i = k then 1 else 0) -
        (ClassicalAnalysis.puncturedFrame m).om i * (ClassicalAnalysis.puncturedFrame m).om k :=
  (ClassicalAnalysis.puncturedFrame m).ang_om i k

/-- **[Bra18, §4], p. 11**: `∂_{ωⱼ}[ω] = eⱼ − ωⱼω`. -/
theorem section_4_ang_omega {m : ℕ} (x : ClassicalAnalysis.punctured m) (j : Fin m) :
    frameVec (ClassicalAnalysis.puncturedEval x)
        (fun k => (ClassicalAnalysis.puncturedFrame m).ang j
          ((ClassicalAnalysis.puncturedFrame m).om k)) =
      cliffordE j - ((ClassicalAnalysis.puncturedEval x
        ((ClassicalAnalysis.puncturedFrame m).om j) : ℝ) : ℂ) •
          omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) :=
  frameVec_ang_om _ _ j

/-- **[Bra18, §4], p. 11**: `∂_ω[ωⱼ] = eⱼ − ωⱼω`. -/
theorem section_4_sphDirac_om {m : ℕ} (x : ClassicalAnalysis.punctured m) (j : Fin m) :
    frameVec (ClassicalAnalysis.puncturedEval x)
        (fun i => (ClassicalAnalysis.puncturedFrame m).ang i
          ((ClassicalAnalysis.puncturedFrame m).om j)) =
      cliffordE j - ((ClassicalAnalysis.puncturedEval x
        ((ClassicalAnalysis.puncturedFrame m).om j) : ℝ) : ℂ) •
          omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) :=
  frameVec_ang_om_right _ _ j

/-- **[Bra18, §4], p. 11**: `∂_ω[ω] = 1 − m`. -/
theorem section_4_sphDirac_omega {m : ℕ} (x : ClassicalAnalysis.punctured m) :
    ∑ j, cliffordE j * frameVec (ClassicalAnalysis.puncturedEval x)
        (fun k => (ClassicalAnalysis.puncturedFrame m).ang j
          ((ClassicalAnalysis.puncturedFrame m).om k)) = (1 - (m : ℂ)) • 1 :=
  sum_cliffordE_mul_frameVec_ang_om _ _

/-- **[Bra18, §4], p. 11**: `E = r∂_r`, `∂_r` the derivative along the ray through `x`. -/
theorem section_4_euler {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    HasDerivAt (fun t : ℝ => ClassicalAnalysis.extendPunct (f : ClassicalAnalysis.punctured m → ℝ)
      (t • (ClassicalAnalysis.radiusAt (x : Fin m → ℝ))⁻¹ • (x : Fin m → ℝ)))
      (ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial f))
        (ClassicalAnalysis.radiusAt (x : Fin m → ℝ)) ∧
      (ClassicalAnalysis.puncturedFrame m).euler f =
        (ClassicalAnalysis.puncturedFrame m).r * (ClassicalAnalysis.puncturedFrame m).radial f :=
  ⟨ClassicalAnalysis.hasDerivAt_ray_radial f x,
    (ClassicalAnalysis.puncturedFrame m).euler_eq_r_mul_radial f⟩

/-- **[Bra18, §4], p. 11**: `Γ = −ω∂_ω = −Σ_{j<k} eⱼeₖ(ωⱼ∂_{ωₖ} − ωₖ∂_{ωⱼ})`. -/
theorem section_4_gamma {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
      -(omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
        sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f) ∧
      ∀ j k, (ClassicalAnalysis.puncturedFrame m).om j * (ClassicalAnalysis.puncturedFrame m).ang k f -
        (ClassicalAnalysis.puncturedFrame m).om k * (ClassicalAnalysis.puncturedFrame m).ang j f =
          (ClassicalAnalysis.puncturedFrame m).angMom j k f :=
  ⟨gammaVec_eq _ _ f, fun j k => (ClassicalAnalysis.puncturedFrame m).om_mul_ang_sub j k f⟩

/-- **[Bra18, §4], p. 11**, `m = 2`: `Γ = −e₁e₂∂_θ`. -/
theorem section_4_gamma_two (f : (Fin 2 → ℝ) → ℝ) (r θ : ℝ) :
    -∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2),
        ((ClassicalAnalysis.angMomAt f (ClassicalAnalysis.polarTwo r θ) p.1 p.2 : ℝ) : ℂ) •
          (cliffordE p.1 * cliffordE p.2) =
      -(((ClassicalAnalysis.thetaDerivTwo f r θ : ℝ) : ℂ) • (cliffordE (m := 2) 0 * cliffordE 1)) :=
  gamma_polarTwo f r θ

/-- **[Bra18, §4], p. 11**, `m = 3`: `Γ = e₂e₃(sin φ∂_θ + cot θ cos φ∂_φ) + e₃e₁(cot θ sin φ∂_φ − cos φ∂_θ) + e₁e₂(−∂_φ)`. -/
theorem section_4_gamma_three (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    -∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2),
        ((ClassicalAnalysis.angMomAt f (ClassicalAnalysis.sphThree r θ φ) p.1 p.2 : ℝ) : ℂ) •
          (cliffordE p.1 * cliffordE p.2) =
      ((Real.sin φ * ClassicalAnalysis.thetaDerivThree f r θ φ + Real.cos θ / Real.sin θ *
          Real.cos φ * ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) •
          (cliffordE (m := 3) 1 * cliffordE 2) +
        ((Real.cos θ / Real.sin θ * Real.sin φ * ClassicalAnalysis.phiDerivThree f r θ φ -
          Real.cos φ * ClassicalAnalysis.thetaDerivThree f r θ φ : ℝ) : ℂ) •
            (cliffordE 2 * cliffordE 0) +
        ((-ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) • (cliffordE 0 * cliffordE 1) :=
  gamma_sphThree f r θ φ hs

/-- **[Bra18, §4], p. 12**: `∂_rad = ω∂_r = −x⁻¹E`: `x∂_rad = −E`. -/
theorem section_4_rad {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    frameVec (ClassicalAnalysis.puncturedEval x) (ClassicalAnalysis.puncturedFrame m).X *
        (((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial f) : ℝ) :
          ℂ) • omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).euler f) : ℝ) :
        ℂ) • (1 : ComplexClifford m)) :=
  frameVec_X_mul_rad _ _ f

/-- **[Bra18, §4], p. 12**: `∂_ang = r⁻¹∂_ω = −x⁻¹Γ`: `x∂_ang = −Γ`. -/
theorem section_4_ang {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    frameVec (ClassicalAnalysis.puncturedEval x) (ClassicalAnalysis.puncturedFrame m).X *
        (((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f) =
      -gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  frameVec_X_mul_ang _ _ f

/-- **[Bra18, Lemma 3], p. 17, and §4, p. 11**: `r²∂_r² = E(E − 1) = ∑ⱼ∑ₖ xⱼxₖ∂ⱼ∂ₖ` on the
smooth functions off the origin. -/
theorem lemma_3 {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m) :
    (ClassicalAnalysis.puncturedFrame m).r * (ClassicalAnalysis.puncturedFrame m).r * (ClassicalAnalysis.puncturedFrame m).radial ((ClassicalAnalysis.puncturedFrame m).radial f) =
        (ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler f) - (ClassicalAnalysis.puncturedFrame m).euler f ∧
      (ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler f) - (ClassicalAnalysis.puncturedFrame m).euler f =
        ∑ j, ∑ k, (ClassicalAnalysis.puncturedFrame m).X j * (ClassicalAnalysis.puncturedFrame m).X k * (ClassicalAnalysis.puncturedFrame m).d j ((ClassicalAnalysis.puncturedFrame m).d k f) :=
  ⟨(ClassicalAnalysis.puncturedFrame m).r_mul_r_mul_radial_radial f, (ClassicalAnalysis.puncturedFrame m).euler_euler_sub_euler f⟩

/-- **[Bra18, §4], p. 11**: `r³∂_r³ = E(E − 1)(E − 2) = ∑ⱼ∑ₖ∑ₗ xⱼxₖxₗ∂ⱼ∂ₖ∂ₗ` on the smooth
functions off the origin, `E(E − 1)(E − 2) = E³ − 3E² + 2E`. -/
theorem section_4_r_cube {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m) :
    (ClassicalAnalysis.puncturedFrame m).r * (ClassicalAnalysis.puncturedFrame m).r * (ClassicalAnalysis.puncturedFrame m).r * (ClassicalAnalysis.puncturedFrame m).radial ((ClassicalAnalysis.puncturedFrame m).radial ((ClassicalAnalysis.puncturedFrame m).radial f)) =
        (ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler f)) - 3 * (ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler f) +
          2 * (ClassicalAnalysis.puncturedFrame m).euler f ∧
      (ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler f)) - 3 * (ClassicalAnalysis.puncturedFrame m).euler ((ClassicalAnalysis.puncturedFrame m).euler f) +
          2 * (ClassicalAnalysis.puncturedFrame m).euler f =
        ∑ j, ∑ k, ∑ l, (ClassicalAnalysis.puncturedFrame m).X j * (ClassicalAnalysis.puncturedFrame m).X k * (ClassicalAnalysis.puncturedFrame m).X l *
          (ClassicalAnalysis.puncturedFrame m).d j ((ClassicalAnalysis.puncturedFrame m).d k ((ClassicalAnalysis.puncturedFrame m).d l f)) :=
  ⟨(ClassicalAnalysis.puncturedFrame m).r_cube_radial_cube f, (ClassicalAnalysis.puncturedFrame m).euler_cubic_eq_sum f⟩

/-- **[Bra18, Definition 1, (9)], p. 12**: `∂_radT = (ω∂_r)T = [−x⁻¹ET]`. -/
theorem definition_1 {m : ℕ} (T : CliffordDist m) : radialDiracD T = divX (-eulerD T) :=
  rfl

/-- **[Bra18, Definition 1, (10)], p. 12**: `∂_angT = (r⁻¹∂_ω)T = [−x⁻¹ΓT]`. -/
theorem definition_1_ang {m : ℕ} (T : CliffordDist m) : angularDiracD T = divX (-gammaD T) :=
  rfl

/-- **[Bra18, (11)], p. 12, the entanglement condition**: for `S₁ ∈ ∂_radT`,
`S₂ ∈ ∂_angT`, the difference `∂T − S₁ − S₂` is a null-solution of `x`. -/
theorem equation_11 {m : ℕ} {T S₁ S₂ : CliffordDist m} (h₁ : S₁ ∈ radialDiracD T)
    (h₂ : S₂ ∈ angularDiracD T) : diracD T - S₁ - S₂ ∈ divX 0 :=
  diracD_sub_mem_divX_zero h₁ h₂

/-- **[Bra18, Example 3], pp. 12–13**: for `U = x/r^m = U_{1−m}`, `EU = −(m − 1)U`,
`ΓU = (m − 1)U`, `∂U = −a_mδ`, and `(ω∂_r)U ∋ (m − 1)/r^m + δc₀`, `(r⁻¹∂_ω)U ∋ −(m − 1)/r^m + δc₁`
for all constants. -/
theorem example_3 {m : ℕ} (hm : 0 < m) (c₀ c₁ : ComplexClifford m) :
    eulerD (distU m (1 - m)) = (1 - (m : ℂ)) • distU m (1 - m) ∧
      gammaD (distU m (1 - m)) = ((m : ℂ) - 1) • distU m (1 - m) ∧
      diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m ∧
      ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₀ (deltaD m) ∈ radialDiracD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₁ (deltaD m) ∈ angularDiracD (distU m (1 - m)) :=
  ⟨eulerD_distU_one_sub hm, gammaD_distU _, diracD_distU_one_sub,
    (dirac_distU_signumT_one_sub hm c₀ c₁ 0).1, (dirac_distU_signumT_one_sub hm c₀ c₁ 0).2.1⟩

/-- **[Bra18, Example 3], p. 13, the entanglement condition**: the representatives
`(m − 1)/r^m + δc₀` and `−(m − 1)/r^m + δc₁` add up to `∂U = −a_mδ` if and only if
`c₀ + c₁ = −a_m`. -/
theorem example_3_entanglement {m : ℕ} (c₀ c₁ : ComplexClifford m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₀ (deltaD m) +
        (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₁ (deltaD m)) = diracD (distU m (1 - m)) ↔
      c₀ + c₁ = -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  entanglement_distU_one_sub c₀ c₁

/-- **[Bra18, §4, Case 1], p. 13**: for a radial `T`, `(r⁻¹∂_ω)T = 0` and `(ω∂_r)T = ∂T`, both
in the classes of Definition 1. -/
theorem section_4_case_1 {m : ℕ} {T : CliffordDist m} (h : IsRadialD T) :
    diracD T ∈ radialDiracD T ∧ (0 : CliffordDist m) ∈ angularDiracD T :=
  ⟨diracD_mem_radialDiracD_of_isRadialD h, zero_mem_angularDiracD_of_isRadialD h⟩

/-- **[Bra18, §4, Case 1], p. 13**: for a radial `T`, `−x⁻¹ET = ∂T` is "confirmed by
`x∂T = −(E + Γ)T = −ET`". -/
theorem section_4_case_1_confirm {m : ℕ} {T : CliffordDist m} (h : IsRadialD T) :
    vecMulD (diracD T) = -eulerD T :=
  diracD_mem_radialDiracD_of_isRadialD h

/-- **[Bra18, Example 4], p. 13**: `(r⁻¹∂_ω)δ = 0`, `(ω∂_r)δ = ∂δ`, and `x⁻¹δ = (1/m)∂δ`. -/
theorem example_4 {m : ℕ} (hm : 0 < m) :
    (0 : CliffordDist m) ∈ angularDiracD (deltaD m) ∧ diracDeltaPow m 1 ∈ radialDiracD (deltaD m) ∧
      ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ divX (deltaD m) :=
  ⟨zero_mem_angularDiracD_deltaD, diracDeltaPow_one_mem_radialDiracD,
    smul_diracDeltaPow_one_mem_divX_deltaD hm⟩

/-- **[Bra18, Example 4], p. 13, and [BSV17, Proposition 2]**: for `m ≥ 2` the continuous
signum-radial member of `(ω∂_r)δ = [−x⁻¹Eδ]` is `∂δ`, whose components are [BSV17]'s real
`∂ⱼδ`. -/
theorem example_4_unique {m : ℕ} (hm : 2 ≤ m) {S : CliffordDist m}
    (hS : S ∈ radialDiracD (deltaD m)) (hc : IsContinuousD S) (hs : IsSignumRadialD S) :
    S = ∑ j, lmulD (cliffordE j) (realScalarD (distCoordDeriv m j (deltaLinear m))) := by
  rw [eq_of_mem_radialDiracD_deltaD hm hS hc hs, diracDeltaPow_one_eq_sum]

/-- **[Bra18, §4, Case 2], p. 14**: for an angular `T`, read as `ET = 0`, `(ω∂_r)T = 0` and
`(r⁻¹∂_ω)T = ∂T`, both in the classes of Definition 1. -/
theorem section_4_case_2 {m : ℕ} {T : CliffordDist m} (h : eulerD T = 0) :
    (0 : CliffordDist m) ∈ radialDiracD T ∧ diracD T ∈ angularDiracD T :=
  ⟨zero_mem_radialDiracD_of_eulerD_eq_zero h, diracD_mem_angularDiracD_of_eulerD_eq_zero h⟩

/-- **[Bra18, Example 5], p. 14**: for `ω = U₀` (`m ≥ 2`): `Eω = 0`, so `(ω∂_r)ω = 0`,
`(r⁻¹∂_ω)ω = ∂ω = −(m − 1)/r`, and `x⁻¹ω = 1/r`. -/
theorem example_5 {m : ℕ} (hm : 2 ≤ m) :
    eulerD (distU m 0) = 0 ∧ (0 : CliffordDist m) ∈ radialDiracD (distU m 0) ∧
      diracD (distU m 0) = -((m : ℂ) - 1) • distT m (-1) ∧
      diracD (distU m 0) ∈ angularDiracD (distU m 0) ∧ distT m (-1) ∈ divX (distU m 0) :=
  spherical_actions_distU_zero hm

/-- **[Bra18, §4 (iii)], p. 14**: for `T` homogeneous of degree `k ≠ −m + 1` the actions of `ω∂_r`
and `r⁻¹∂_ω`, classes `S + δc` of degree `k − 1`, are uniquely determined, `δ` being homogeneous of
degree `−m`: the class `S + δc` has at most one member homogeneous of degree `k − 1`. -/
theorem section_4_iii {m : ℕ} {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (k - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_isHomogeneousD hk S

/-- **[Bra18, §4 (iv)], p. 14**: for `T` radial and homogeneous of degree `k ≠ 0`,
`x⁻¹T = −(1/k)∂T`. -/
theorem section_4_iv {m : ℕ} {T : CliffordDist m} (hR : IsRadialD T) {k : ℂ} (hk : k ≠ 0)
    (hh : IsHomogeneousD k T) : (-(1 / k)) • diracD T ∈ divX T :=
  neg_inv_smul_diracD_mem_divX hR hk hh

/-- **[Bra18, §4 (iv)], p. 14**: for `T` radial (and homogeneous, even of degree `−m + 1`) the
actions of `ω∂_r` and `r⁻¹∂_ω` are uniquely determined, `δc` not being signum-radial: on the class
`S + δc` (`m ≥ 2`), and on the full class for its continuous members. -/
theorem section_4_iv_unique {m : ℕ} (hm : 2 ≤ m) (S T : CliffordDist m) :
    {R ∈ deltaCoset S | IsSignumRadialD R}.Subsingleton ∧
      {R ∈ divX T | IsContinuousD R ∧ IsSignumRadialD R}.Subsingleton :=
  ⟨subsingleton_deltaCoset_isSignumRadialD hm S, subsingleton_divX_isSignumRadialD hm T⟩

/-! ### §5: the Laplace operator in spherical co-ordinates (pp. 16–20) -/

/-- **[Bra18, §5], p. 16**: `∂_rad∂_rad = −∂_r²`. -/
theorem section_5_rad_rad {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
          (ClassicalAnalysis.puncturedFrame m).radial f) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).radial
        ((ClassicalAnalysis.puncturedFrame m).radial f)) : ℝ) : ℂ) • (1 : ComplexClifford m)) :=
  radOp_rad _ _ f

/-- **[Bra18, §5], p. 16**: `∂_rad∂_ang = −r⁻²ω∂_ω + r⁻¹ω∂_ω∂_r`. -/
theorem section_5_rad_ang {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).ang l f) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).rinv *
        (ClassicalAnalysis.puncturedFrame m).rinv) : ℝ) : ℂ) •
          (omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
            sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f)) +
        ((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          (omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
            sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
              ((ClassicalAnalysis.puncturedFrame m).radial f)) :=
  radOp_ang _ _ f

/-- **[Bra18, §5], p. 16**: `∂_ang∂_rad = −(m − 1)r⁻¹∂_r − r⁻¹∂_rω∂_ω`. -/
theorem section_5_ang_rad {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
          (ClassicalAnalysis.puncturedFrame m).radial f) =
      -((((m : ℝ) - 1) * ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).rinv *
        (ClassicalAnalysis.puncturedFrame m).radial f) : ℝ) : ℂ) • (1 : ComplexClifford m) -
        ((ClassicalAnalysis.puncturedEval x (ClassicalAnalysis.puncturedFrame m).rinv : ℝ) : ℂ) •
          (omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
            sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
              ((ClassicalAnalysis.puncturedFrame m).radial f)) :=
  angOp_rad _ _ f

/-- **[Bra18, §5], p. 16**: `∂_ang∂_ang = r⁻²∂_ω²`. -/
theorem section_5_ang_ang {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
        (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).ang l f) =
      ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).rinv *
        (ClassicalAnalysis.puncturedFrame m).rinv) : ℝ) : ℂ) •
          sphDiracSq (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  angOp_ang _ _ f

/-- **[Bra18, §5], p. 16**: `Δ = −(∂_rad + ∂_ang)²`: the four products sum to `−Δ`. -/
theorem section_5_four_products {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
            (ClassicalAnalysis.puncturedFrame m).radial f) +
        radOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
            (ClassicalAnalysis.puncturedFrame m).ang l f) +
        angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).om l *
            (ClassicalAnalysis.puncturedFrame m).radial f) +
        angOp (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x)
          (fun l => (ClassicalAnalysis.puncturedFrame m).rinv *
            (ClassicalAnalysis.puncturedFrame m).ang l f) =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).laplacian f) : ℝ) :
        ℂ) • (1 : ComplexClifford m)) :=
  four_products_sum _ _ f

/-- **[Bra18, §5], p. 16**: `Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`. -/
theorem section_5_laplace {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m) :
    (ClassicalAnalysis.puncturedFrame m).laplacian f =
      (ClassicalAnalysis.puncturedFrame m).radial ((ClassicalAnalysis.puncturedFrame m).radial f) +
        ((m : ClassicalAnalysis.puncturedSmooth m) - 1) * (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).radial f +
        (ClassicalAnalysis.puncturedFrame m).rinv * (ClassicalAnalysis.puncturedFrame m).rinv *
          (ClassicalAnalysis.puncturedFrame m).lapBeltrami f :=
  (ClassicalAnalysis.puncturedFrame m).laplacian_eq f

/-- **[Bra18, §5], p. 16**: `Δ* = ω∂_ω − ∂_ω²`. -/
theorem section_5_lapBeltrami {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
        ℝ) : ℂ) • (1 : ComplexClifford m) =
      omegaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) *
          sphDiracVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f -
        sphDiracSq (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  lapBeltrami_eq_omega_sub_sq _ _ f

/-- **[Bra18, §5], p. 16**: `Δ* = −∂_ω·∂_ω`, with `ω∧∂_ω = ∂_ω∧∂_ω`. -/
theorem section_5_lapBeltrami_wedge {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    ((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
        ℝ) : ℂ) • (1 : ComplexClifford m) =
      frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
          (ClassicalAnalysis.puncturedFrame m).om j * (ClassicalAnalysis.puncturedFrame m).ang k f -
            (ClassicalAnalysis.puncturedFrame m).om k * (ClassicalAnalysis.puncturedFrame m).ang j f) -
        -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
          ℝ) : ℂ) • (1 : ComplexClifford m)) -
        frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
          (ClassicalAnalysis.puncturedFrame m).ang j ((ClassicalAnalysis.puncturedFrame m).ang k f) -
            (ClassicalAnalysis.puncturedFrame m).ang k ((ClassicalAnalysis.puncturedFrame m).ang j f)) :=
  lapBeltrami_eq_wedge_sub_dot_sub_wedge _ _ f

/-- **[Bra18, §5], p. 16**: `−Γ = ω∂_ω = ω∧∂_ω = ∂_ω∧∂_ω`. -/
theorem section_5_wedge {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
        (ClassicalAnalysis.puncturedFrame m).om j * (ClassicalAnalysis.puncturedFrame m).ang k f -
          (ClassicalAnalysis.puncturedFrame m).om k * (ClassicalAnalysis.puncturedFrame m).ang j f) =
        -gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f ∧
      frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
        (ClassicalAnalysis.puncturedFrame m).ang j ((ClassicalAnalysis.puncturedFrame m).ang k f) -
          (ClassicalAnalysis.puncturedFrame m).ang k ((ClassicalAnalysis.puncturedFrame m).ang j f)) =
        -gammaVec (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f :=
  ⟨frameBivec_om_ang_sub _ _ f, frameBivec_ang_ang_sub _ _ f⟩

/-- **[Bra18, §5], p. 17**: `−∂_ω² = Δ* + Γ`, a scalar and a bivector part. -/
theorem section_5_sphDirac_sq {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m)
    (x : ClassicalAnalysis.punctured m) :
    sphDiracSq (ClassicalAnalysis.puncturedFrame m) (ClassicalAnalysis.puncturedEval x) f =
      -(((ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).lapBeltrami f) :
        ℝ) : ℂ) • (1 : ComplexClifford m)) +
        frameBivec (ClassicalAnalysis.puncturedEval x) (fun j k =>
          (ClassicalAnalysis.puncturedFrame m).ang j ((ClassicalAnalysis.puncturedFrame m).ang k f) -
            (ClassicalAnalysis.puncturedFrame m).ang k ((ClassicalAnalysis.puncturedFrame m).ang j f)) :=
  sphDiracSq_eq _ _ f

/-- **[Bra18, §5], p. 16**, `m = 2`: `Δ* = |∂_ω|² = ∂_θ²`: `L₁₂ = ∂_θ` is the derivative along the
rotation in the plane, and `Δ*f` the derivative along it of `L₁₂f`. -/
theorem section_5_lapBeltrami_two (f : ClassicalAnalysis.puncturedSmooth 2)
    (x : ClassicalAnalysis.punctured 2) :
    HasDerivAt (fun θ => ClassicalAnalysis.extendPunct (f : ClassicalAnalysis.punctured 2 → ℝ)
        (ClassicalAnalysis.planeRotationCoord 0 1 θ x))
        (ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame 2).angMom 0 1 f)) 0 ∧
      HasDerivAt (fun θ => ClassicalAnalysis.extendPunct
        ((ClassicalAnalysis.puncturedFrame 2).angMom 0 1 f : ClassicalAnalysis.punctured 2 → ℝ)
        (ClassicalAnalysis.planeRotationCoord 0 1 θ x))
        (ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame 2).lapBeltrami f)) 0 :=
  ClassicalAnalysis.hasDerivAt_planeRotationCoord_lapBeltrami_two f x

/-- **[Bra18, §5], p. 17**, `m = 3`: `−Γ = ∂_ω ∧ ∂_ω = e₁e₂∂_φ + e₁e₃(−cos φ∂_θ + (sin φ/tan θ)∂_φ) +
e₂e₃(−sin φ∂_θ − (cos φ/tan θ)∂_φ)`. -/
theorem section_5_gamma_three (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2),
        ((ClassicalAnalysis.angMomAt f (ClassicalAnalysis.sphThree r θ φ) p.1 p.2 : ℝ) : ℂ) •
          (cliffordE p.1 * cliffordE p.2) =
      ((ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) • (cliffordE (m := 3) 0 * cliffordE 1) +
        ((-Real.cos φ * ClassicalAnalysis.thetaDerivThree f r θ φ +
          Real.sin φ / Real.tan θ * ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) •
            (cliffordE (m := 3) 0 * cliffordE 2) +
        ((-Real.sin φ * ClassicalAnalysis.thetaDerivThree f r θ φ -
          Real.cos φ / Real.tan θ * ClassicalAnalysis.phiDerivThree f r θ φ : ℝ) : ℂ) •
            (cliffordE (m := 3) 1 * cliffordE 2) :=
  neg_gamma_sphThree f r θ φ hs

/-- **[Bra18, Proposition 2], p. 17**: `∂_ω² = Γ² − (m − 1)Γ`. -/
theorem proposition_2 {m : ℕ} (T : CliffordDist m) : angularSqD T = gammaD (gammaD T) -
    ((m : ℂ) - 1) • gammaD T :=
  angularSqD_eq T

/-- **[Bra18, Proposition 2], p. 17**: `Δ* = (m − 2)Γ − Γ²`. -/
theorem proposition_2_lapBeltrami {m : ℕ} (T : CliffordDist m) : -gammaD T - angularSqD T =
    lapBeltramiD T :=
  neg_gammaD_sub_angularSqD T

/-- **[Bra18, Proposition 3], p. 17**: `Δ* = ∑_{j<k} L_{jk}² = ∑_{j<k} ∂²_{θ_{jk}}` on the smooth
functions off the origin, `L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ` being the derivative `∂_{θ_{jk}}` along the rotation
in the `(xⱼ, xₖ)`-plane. -/
theorem proposition_3 {m : ℕ} (f : ClassicalAnalysis.puncturedSmooth m) :
    (ClassicalAnalysis.puncturedFrame m).lapBeltrami f = ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      (ClassicalAnalysis.puncturedFrame m).angMom p.1 p.2 ((ClassicalAnalysis.puncturedFrame m).angMom p.1 p.2 f) ∧
      ∀ (g : ClassicalAnalysis.puncturedSmooth m) (x : ClassicalAnalysis.punctured m) (j k : Fin m),
        HasDerivAt (fun θ => ClassicalAnalysis.extendPunct (g : ClassicalAnalysis.punctured m → ℝ)
          (ClassicalAnalysis.planeRotationCoord j k θ x))
          (ClassicalAnalysis.puncturedEval x ((ClassicalAnalysis.puncturedFrame m).angMom j k g)) 0 :=
  ⟨(ClassicalAnalysis.puncturedFrame m).lapBeltrami_eq_sum_angMom_sq f, ClassicalAnalysis.hasDerivAt_planeRotationCoord_angMom⟩

/-- **[Bra18, Proposition 4], p. 18**: `∂_r²T = [r⁻²E(E − 1)T]`. -/
theorem proposition_4 {m : ℕ} (T : CliffordDist m) :
    radialSecondD T = divNormSq (eulerD (eulerD T) - eulerD T) :=
  rfl

/-- **[Bra18, Proposition 4], p. 18**: `r⁻¹∂_rT = [r⁻²ET]`. -/
theorem proposition_4_first {m : ℕ} (T : CliffordDist m) :
    radialFirstOverRD T = divNormSq (eulerD T) :=
  rfl

/-- **[Bra18, Proposition 4], p. 18**: `r⁻²Δ*T = [r⁻²((m − 2)Γ − Γ²)T]`. -/
theorem proposition_4_lapBeltrami {m : ℕ} (T : CliffordDist m) :
    lapBeltramiOverR2D T = divNormSq (lapBeltramiD T) :=
  rfl

/-- **[Bra18, Proposition 4 (i)], p. 18**: for `xS₁ = −ET`, `xS₂ = ES₁` and any constants,
`S₂ + δc₂ − Σⱼ∂ⱼδc₁ⱼ ∈ ∂_r²T`. -/
theorem proposition_4_i {m : ℕ} {T S₁ S₂ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₂ : vecMulD S₂ = eulerD S₁) (c₂ : ComplexClifford m) (c₁ : Fin m → ComplexClifford m) : S₂ +
    rmulD c₂ (deltaD m) - ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) ∈ radialSecondD T :=
  mem_radialSecondD h₁ h₂ c₂ c₁

/-- **[Bra18, Proposition 4 (ii)], p. 18**: for `xS₁ = −ET`, `xS₃ = S₁` and any constants,
`S₃ + (1/m)Σⱼ∂ⱼδc₁ⱼ + δc₃ ∈ r⁻¹∂_rT`. -/
theorem proposition_4_ii {m : ℕ} {T S₁ S₃ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₃ : vecMulD S₃ = S₁) (c₁ : Fin m → ComplexClifford m) (c₃ : ComplexClifford m) : S₃ +
    (1 / (m : ℂ)) • ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) + rmulD c₃ (deltaD m) ∈
    radialFirstOverRD T :=
  mem_radialFirstOverRD h₁ h₃ c₁ c₃

/-- **[Bra18, Proposition 4 (iii)], p. 18**: for `r²S₄ = Δ*T` and any constants,
`S₄ + δc₄ + Σⱼ∂ⱼδc₅ⱼ ∈ r⁻²Δ*T`. -/
theorem proposition_4_iii {m : ℕ} {T S₄ : CliffordDist m} (h₄ : normSqMulD S₄ = lapBeltramiD T)
    (c₄ : ComplexClifford m) (c₅ : Fin m → ComplexClifford m) : S₄ + rmulD c₄ (deltaD m) + ∑ j,
    rmulD (c₅ j) (coordDerivD j (deltaD m)) ∈ lapBeltramiOverR2D T :=
  mem_lapBeltramiOverR2D h₄ c₄ c₅

/-- **[Bra18, Remark 1], p. 19**: representatives of `∂_r²T`, `r⁻¹∂_rT`, `r⁻²Δ*T` add up to
`ΔT` up to the kernel of `r²`: `r²(A + (m − 1)B + C) = r²ΔT`. -/
theorem remark_1 {m : ℕ} {T A B C : CliffordDist m} (hA : A ∈ radialSecondD T)
    (hB : B ∈ radialFirstOverRD T) (hC : C ∈ lapBeltramiOverR2D T) : normSqMulD
    (A + ((m : ℂ) - 1) • B + C) = normSqMulD (lapD T) :=
  normSqMulD_entanglement hA hB hC

/-- **[Bra18, Remark 2], p. 20**: for a radial `T`, `Δ*T = 0`, and representatives of `∂_r²T`,
`r⁻¹∂_rT` add up to `ΔT` up to the kernel of `r²`. -/
theorem remark_2 {m : ℕ} {T A B : CliffordDist m} (h : IsRadialD T) (hA : A ∈ radialSecondD T)
    (hB : B ∈ radialFirstOverRD T) :
    lapBeltramiD T = 0 ∧ normSqMulD (A + ((m : ℂ) - 1) • B) = normSqMulD (lapD T) :=
  lapBeltramiD_eq_zero_and_entanglement_of_isRadialD h hA hB

/-- **[Bra18, Example 6], p. 20**: for `T = 1/r^{m−2} = T_{2−m}`, `∂_r²T ∋ (m − 1)(m − 2)/r^m + δc₀`
(the value `c₀ = −(m − 2)a_m`), `r⁻¹∂_rT ∋ −(m − 2)(1/r^m + δc₃)`, `r⁻²Δ*T ∋ 0`; the constants
are fixed by the entanglement (`example_6_entanglement`). -/
theorem example_6 {m : ℕ} (c₃ c₄ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
    (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈ radialSecondD (distT m (2 - m)) ∧
    (2 - (m : ℂ)) • signumT m (1 - m) ∈ radialDerivD (distT m (2 - m)) ∧ -((m : ℂ) - 2) •
    (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m)) ∈ sRadialDiv ((2 - (m : ℂ)) • signumT m (1 - m)) ∧
    -((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m)) ∈ radialFirstOverRD
    (distT m (2 - m)) ∧ (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (2 - m)) ∧ -((m : ℂ) - 1)
    • distT m (-(m : ℂ)) - ((m : ℂ) - 1) • rmulD c₄ (deltaD m) ∈ zStarOverR2D (distT m (2 - m)) :=
  lapParts_distT_two_sub c₃ c₄

/-- **[Bra18, Example 6], p. 20, the entanglement condition** (`m ≥ 3`): with
`c₀ = −(m − 2)a_m`, the values add up to `ΔT = −(m − 2)a_mδ` if and only if `c₁ = −(m − 2)c₃ = 0`,
i.e. `c₀ + (m − 1)c₁ = −(m − 2)a_m`. -/
theorem example_6_entanglement {m : ℕ} (hm : 3 ≤ m) (c₃ : ComplexClifford m) :
    (((m : ℂ) - 1) * ((m : ℂ) - 2)) • distT m (-(m : ℂ)) -
    (((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m + ((m : ℂ) - 1) •
    (-((m : ℂ) - 2) • (distT m (-(m : ℂ)) + rmulD c₃ (deltaD m))) + 0 = lapD (distT m (2 - m)) ↔ c₃
    = 0 :=
  entanglement_distT_two_sub_c₃ hm c₃

/-- **[Bra18, Remark 3], p. 20**: for `T` homogeneous of degree `k ≠ −m + 1, −m + 2`,
`∂_r²T`, `r⁻¹∂_rT`, `r⁻²Δ*T`, classes `S + δc + Σⱼ∂ⱼδcⱼ` of degree `k − 2`, are uniquely
determined; read on that class. On the full class it fails (`remark_3_printed`). -/
theorem remark_3 {m : ℕ} {k : ℂ} (hk₁ : k ≠ -(m : ℂ) + 1) (hk₂ : k ≠ -(m : ℂ) + 2)
    (S : CliffordDist m) : {R ∈ deltaCoset2 S | IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isHomogeneousD hk₁ hk₂ S

/-- **[Bra18, Remark 3], p. 20**, after [BSV17]: `∂_r²δ = ½(m + 1)Δδ`. -/
theorem remark_3_delta {m : ℕ} :
    (((m : ℂ) + 1) / 2) • lapD (deltaD m) ∈ radialSecondD (deltaD m) :=
  half_lapD_deltaD_mem_radialSecondD

/-- **[Bra18, Remark 3], p. 20**, after [BSV17]: `r⁻¹∂_rδ = −½Δδ`. -/
theorem remark_3_delta_first {m : ℕ} :
    (-(1 / 2 : ℂ)) • lapD (deltaD m) ∈ radialFirstOverRD (deltaD m) :=
  neg_half_lapD_deltaD_mem_radialFirstOverRD

/-- **[Bra18, Remark 3], p. 20, and [BSV17, Proposition 1] agree**: for `m ≥ 2` the continuous
radial members of degree `−m − 2` of the classes `∂_r²δ = [r⁻²E(E − 1)δ]` and `r⁻¹∂_rδ = [r⁻²Eδ]`
of Proposition 4 are [BSV17]'s real `½(m + 1)Δδ` and `−½Δδ`. -/
theorem remark_3_delta_unique {m : ℕ} (hm : 2 ≤ m) {A B : CliffordDist m}
    (hA : A ∈ radialSecondD (deltaD m)) (hcA : IsContinuousD A) (hrA : IsRadialD A)
    (hhA : IsHomogeneousD (-(m : ℂ) - 2) A) (hB : B ∈ radialFirstOverRD (deltaD m))
    (hcB : IsContinuousD B) (hrB : IsRadialD B) (hhB : IsHomogeneousD (-(m : ℂ) - 2) B) :
    A = realScalarD ((1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m)) ∧
      B = realScalarD ((-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m)) :=
  ⟨eq_of_mem_radialSecondD_deltaD hm hA hcA hrA hhA,
    eq_of_mem_radialFirstOverRD_deltaD hm hB hcB hrB hhB⟩

/-! ### §6: radial and angular derivatives of distributions (pp. 21–23) -/

/-- **[Bra18, Definition 2], p. 21**: `⟨ωT, ωφ⟩ = ⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
theorem definition_2 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : omegaD T φ = -T
    φ :=
  omegaD_apply T φ

/-- **[Bra18, Example 7], p. 21**: `⟨ωδ, ωφ⟩ = −⟨δ, φ⟩ = −φ(0)`. -/
theorem example_7 {m : ℕ} (φ : 𝓓(euclideanOpens m, ℝ)) : omegaD (deltaD m) φ = -deltaD m φ :=
  omegaD_apply (deltaD m) φ

/-- **[Bra18, Definition 3], p. 21**: `rT = (−xT)^∨`, `⟨rT, ωφ⟩ = ⟨xT, φ⟩`. -/
theorem definition_3 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : radialMulD T φ =
    vecMulD T φ :=
  radialMulD_apply T φ

/-- **[Bra18, Example 8], p. 21**: `rδ = 0`, since `−xδ = 0`. -/
theorem example_8 {m : ℕ} : radialMulD (deltaD m) = 0 :=
  radialMulD_deltaD

/-- **[Bra18, Example 8], p. 21**: `r∂δ = (−m)ωδ`, since `−x∂δ = Eδ = −mδ`. -/
theorem example_8_dirac {m : ℕ} : radialMulD (diracDeltaPow m 1) = -(m : ℂ) • omegaD (deltaD m) :=
  radialMulD_diracDeltaPow_one

/-- **[Bra18, Definition 4], p. 22**: the radial derivative of a distribution,
`[∂_rT] = [−ω∂_rT]^∨ = [x⁻¹ET]^∨ = ωS + ωδc` for `xS = ET`. -/
theorem definition_4 {m : ℕ} (T : CliffordDist m) : radialDerivD T = vee '' divX (eulerD T) :=
  rfl

/-- **[Bra18, Remark 5], p. 22**: for a radial `T`, `∂_rT = (−∂T)^∨`, a member of `[∂_rT]`. -/
theorem remark_5 {m : ℕ} {T : CliffordDist m} (h : IsRadialD T) : vee (-diracD T) ∈ radialDerivD T :=
  vee_neg_diracD_mem_radialDerivD h

/-- **[Bra18, Remark 5], p. 22**: for a radial `T`, `∂_rT` is uniquely determined: the class
`[∂_rT] = vee '' (S + δc)` has at most one member whose associated distribution is signum-radial
(`m ≥ 2`), and on the full class at most one with a continuous signum-radial associated
distribution. -/
theorem remark_5_unique {m : ℕ} (hm : 2 ≤ m) (S T : CliffordDist m) :
    (vee '' {R ∈ deltaCoset S | IsSignumRadialD R}).Subsingleton ∧
      (vee '' {R ∈ divX (eulerD T) | IsContinuousD R ∧ IsSignumRadialD R}).Subsingleton :=
  ⟨subsingleton_image_vee (subsingleton_deltaCoset_isSignumRadialD hm S),
    subsingleton_image_vee (subsingleton_divX_isSignumRadialD hm _)⟩

/-- **[Bra18, Example 9], p. 22**: `∂_rδ = (−∂δ)^∨ = −ω∂δ`, a member of `[∂_rδ]`. -/
theorem example_9 {m : ℕ} : radialDerivDelta m ∈ radialDerivD (deltaD m) :=
  radialDerivDelta_mem_radialDerivD

/-- **[Bra18, Example 9], p. 22**: `∂_rδ = −ω∂δ`. -/
theorem example_9_eq {m : ℕ} : radialDerivDelta m = -omegaD (diracDeltaPow m 1) :=
  rfl

/-- **[Bra18, Example 9], p. 22, and [BSV17] agree**: for `m ≥ 2` the class `[∂_rδ] = [x⁻¹Eδ]^∨` of
Definition 4 has exactly one member whose associated distribution is continuous and signum-radial,
`−ω∂δ`, the signumdistribution associated to `−∂δ`, [BSV17, Proposition 2]'s `−(ω∂_r)δ`. -/
theorem example_9_unique {m : ℕ} (hm : 2 ≤ m) {S : CliffordSignum m}
    (hS : S ∈ radialDerivD (deltaD m)) (hc : IsContinuousD (wedge S))
    (hs : IsSignumRadialD (wedge S)) : S = radialDerivDelta m :=
  eq_of_mem_radialDerivD_deltaD hm hS hc hs

/-- **[Bra18, Remark 6], p. 22**: `(ω∂_r)T^∨ = [−∂_rT]`: for `R ∈ x⁻¹ET`,
`−R^∨ ∈ (ω∂_r)^∨(ωT)`. -/
theorem remark_6 {m : ℕ} {T R : CliffordDist m} (h : R ∈ divX (eulerD T)) :
    vee (-R) ∈ signumPartnerSet radialDiracD (omegaD T) :=
  vee_mem_signumPartnerSet (by rw [radialDiracD, mem_divX, map_neg, h])

/-- **[Bra18, Definition 5], p. 23**: `∂_ωT = (ΓT)^∨`, `⟨ωφ, ∂_ωT⟩ = ⟨φ, −ΓT⟩`. -/
theorem definition_5 {m : ℕ} (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : angularDerivD T φ =
    -gammaD T φ :=
  angularDerivD_apply T φ

/-- **[Bra18, Definition 5], p. 23**: `ω∂_ωT = −ΓT`. -/
theorem definition_5_partner {m : ℕ} (T : CliffordDist m) : sOmega (angularDerivD T) = -gammaD T :=
  sOmega_angularDerivD T

/-- **[Bra18, Example 10], p. 23**: `∂_ωδ = 0`, since `Γδ = 0`. -/
theorem example_10 {m : ℕ} : angularDerivD (deltaD m) = 0 :=
  angularDerivD_deltaD

/-- **[Bra18, Remark 7], p. 23**: `Γ(ωT) = (m − 1)ωT − ∂_ωT`, from `∂_ωω = (1 − m) + Γ`. -/
theorem remark_7 {m : ℕ} (T : CliffordDist m) :
    sGamma (vee T) = vee (((m : ℂ) - 1) • T - gammaD T) :=
  sGamma_vee T

/-- **[Bra18, Example 11], p. 23**: for `x = U₁`, `−ω∂_ωx = Γx = (m − 1)x`,
`∂_ωx = −(m − 1)ˢr` with `ˢr = ˢT₁`, `x^∨ = ˢ(−r)`, and `Γˢ(−r) = 0`. -/
theorem example_11 {m : ℕ} :
    gammaD (distU m 1) = ((m : ℂ) - 1) • distU m 1 ∧
      angularDerivD (distU m 1) = -((m : ℂ) - 1) • signumT m 1 ∧
      vee (distU m 1) = -signumT m 1 ∧ sGamma (-signumT m 1) = 0 :=
  ⟨gammaD_distU 1, angularDerivD_distU 1, vee_distU 1, by rw [map_neg, sGamma_signumT, neg_zero]⟩

/-- **[Bra18, Remark 8], p. 23**: for a radial `T`, `ΓT = 0`, `∂_ωT = 0` and
`∂_ωω(T^∨) = −∂_ωT = 0`. -/
theorem remark_8 {m : ℕ} {T : CliffordDist m} (h : IsRadialD T) :
    gammaD T = 0 ∧ angularDerivD T = 0 := by
  have h0 := gammaD_eq_zero_of_isRadialD h
  exact ⟨h0, by rw [angularDerivD, h0, map_zero]⟩

/-! ### §7: actions on signumdistributions (pp. 24–29) -/

/-- **[Bra18, Definition 6], p. 24**: the action of the signum-partner `P^∨ = ωP(−ω)` on a
signumdistribution, `P^∨ˢU = (PˢU^∧)^∨`. -/
theorem definition_6 {m : ℕ} (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (S : CliffordSignum m) :
    signumPartner P S = vee (P (wedge S)) :=
  signumPartner_apply P S

/-- **[Bra18, Remark 9], p. 24**: for a signum-pair, `P = (−ω)P^∨ω`: `P^∨T^∨ = (PT)^∨`. -/
theorem remark_9 {m : ℕ} (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (T : CliffordDist m) :
    signumPartner P (vee T) = vee (P T) :=
  signumPartner_vee P T

/-- **[Bra18, §7], p. 24**: the signum-pair `(Γ, −∂_ωω) = (Γ, (m − 1) − Γ)`, read backwards: `Γ`
on signumdistributions is the signum-partner of `(m − 1) − Γ`. -/
theorem section_7_gamma {m : ℕ} :
    sGamma (m := m) = signumPartner (((m : ℂ) - 1) • LinearMap.id - gammaD) :=
  rfl

/-- **[Bra18, §7], pp. 24–25**: the signum-pair `(Γ² − 2(m − 1)Γ + (m − 1)², Γ²)`. -/
theorem section_7_gamma_sq {m : ℕ} :
    signumPartner (m := m) (gammaD ∘ₗ gammaD - (2 * ((m : ℂ) - 1)) • gammaD +
      (((m : ℂ) - 1) ^ 2) • LinearMap.id) = sGamma ∘ₗ sGamma :=
  signumPartner_gammaD_sq

/-- **[Bra18, §7], p. 25**: `Z* = Δ*^∨ = −Γ² + mΓ − (m − 1)`, a cartesian operator. -/
theorem section_7_zStar {m : ℕ} (T : CliffordDist m) :
    zStarD T = -gammaD (gammaD T) + (m : ℂ) • gammaD T - ((m : ℂ) - 1) • T :=
  zStarD_apply T

/-- **[Bra18, Example 12], p. 25**: `∂_ω²δ = 0`, `Δ*δ = 0` and `Z*δ = −(m − 1)δ`. -/
theorem example_12 {m : ℕ} :
    angularSqD (deltaD m) = 0 ∧ lapBeltramiD (deltaD m) = 0 ∧
      zStarD (deltaD m) = -((m : ℂ) - 1) • deltaD m := by
  refine ⟨?_, lapBeltramiD_deltaD, zStarD_deltaD⟩
  rw [angularSqD_eq, gammaD_deltaD, map_zero, smul_zero, sub_zero]

/-- **[Bra18, Proposition 5], p. 26**: the signum-Dirac operator is cartesian,
`D = x⁻¹(−E + Γ − (m − 1))`, the class of the signum-partner of `∂` on distributions. -/
theorem proposition_5 {m : ℕ} (T : CliffordDist m) :
    signumDiracD T = divX (-eulerD T + gammaD T - ((m : ℂ) - 1) • T) :=
  rfl

/-- **[Bra18, Proposition 5], p. 26**: `D = ∂ + x⁻¹(2Γ − (m − 1))`. -/
theorem proposition_5_eq {m : ℕ} (T : CliffordDist m) : signumDiracD T = (diracD T + ·) '' divX
    ((2 : ℂ) • gammaD T - ((m : ℂ) - 1) • T) :=
  signumDiracD_eq_diracD_add T

/-- **[Bra18, Proposition 5], p. 26**: `D = −∂ + x⁻¹(−2E − (m − 1))`. -/
theorem proposition_5_eq_neg {m : ℕ} (T : CliffordDist m) : signumDiracD T = (-diracD T + ·) '' divX
    (-(2 : ℂ) • eulerD T - ((m : ℂ) - 1) • T) :=
  signumDiracD_eq_neg_diracD_add T

/-- **[Bra18, Proposition 5], p. 26**: `−r⁻¹∂_ωT + (m − 1)r⁻¹ωT ⊆ x⁻¹(Γ − (m − 1))T`,
with `r⁻¹ω = −x⁻¹`. -/
theorem proposition_5_angular {m : ℕ} {T A B : CliffordDist m} (hA : A ∈ angularDiracD T) (hB : B ∈ divX T)
    : -A - ((m : ℂ) - 1) • B ∈ angularDiracPartnerD T :=
  neg_add_mem_angularDiracPartnerD hA hB

/-- **[Bra18, Remark 10], p. 27**: the signum-pair `[D, ∂]` defines `∂` on
signumdistributions, a class. -/
theorem remark_10 {m : ℕ} (S : CliffordSignum m) :
    sDiracClass S = signumPartnerSet signumDiracD S :=
  rfl

/-- **[Bra18, Example 13], p. 26**: `∂(−x) = m`, with `ω∂_r(−x) ∋ 1`, `r⁻¹∂_ω(−x) ∋ m − 1`
(`x = U₁`, `1 = T₀`, `m ≥ 1`). -/
theorem example_13 {m : ℕ} (hm : 0 < m) :
    diracD (-distU m 1) = (m : ℂ) • distT m 0 ∧ distT m 0 ∈ radialDiracD (-distU m 1) ∧
      ((m : ℂ) - 1) • distT m 0 ∈ angularDiracD (-distU m 1) :=
  spherical_actions_neg_distU_one hm

/-- **[Bra18, Example 14], p. 27**: `Dδ = (1/m)∂δ`, `δ` being radial and homogeneous. -/
theorem example_14 {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ signumDiracD (deltaD m) :=
  inv_smul_diracDeltaPow_one_mem_signumDiracD hm

/-- **[Bra18, Example 14], p. 27**: `D∂δ = ½(m + 1)∂²δ = −½(m + 1)Δδ`. -/
theorem example_14_dirac {m : ℕ} :
    (((m : ℂ) + 1) / 2) • diracDeltaPow m 2 ∈ signumDiracD (diracDeltaPow m 1) :=
  smul_diracDeltaPow_two_mem_signumDiracD

/-- **[Bra18, §7], p. 27**: `D² = −Δ^∨ = −Z`. -/
theorem section_7_D_sq {m : ℕ} (S : CliffordSignum m) : sDirac (sDirac S) = -sLap S := by
  rw [sDirac, sLap, signumPartner_apply, signumPartner_apply, signumPartner_apply, wedge_vee,
    diracD_diracD, map_neg]

/-- **[Bra18, Example 15], p. 27**: `Zδ = −D²δ = (m + 1)/(2m) Δδ`. -/
theorem example_15 {m : ℕ} (hm : 0 < m) :
    (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ∈ signumLapD (deltaD m) :=
  smul_lapD_deltaD_mem_signumLapD hm

/-- **[Bra18, Definition 8], p. 28**: `⟨ωˢU, φ⟩ = ⟨−ˢU^∧, φ⟩ = ⟨ˢU, ωφ⟩`. -/
theorem definition_8 {m : ℕ} (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    sOmega S φ = S φ := by
  rw [sOmega, LinearMap.neg_apply, wedge_apply, neg_neg]

/-- **[Bra18, Definition 7], p. 28**: the cross-partner `Q^c ˢU = Q(ˢU^∧)` of an operator `Q` from
distributions to signumdistributions; for `Q = ω` it is `−ω` on signumdistributions. -/
theorem definition_7 {m : ℕ} (S : CliffordSignum m) : -sOmega S = wedge S := by
  rw [sOmega, neg_neg]

/-- **[Bra18, Definition 9], p. 28**: `rˢU = x(ˢU)^∧`. -/
theorem definition_9 {m : ℕ} (S : CliffordSignum m) : sRadialMul S = vecMulD (wedge S) :=
  rfl

/-- **[Bra18, Definition 10], p. 29**: the radial derivative of a signumdistribution, the class
`[∂_rˢU] = [−x⁻¹EˢU^∧]`. -/
theorem definition_10 {m : ℕ} (S : CliffordSignum m) :
    sRadialDeriv S = (fun R => -R) '' divX (eulerD (wedge S)) :=
  rfl

/-- **[Bra18, Definition 11], p. 29**: `∂_ωˢU = ∂_ωω ˢU^∧ = (Γ − (m − 1))ˢU^∧`. -/
theorem definition_11 {m : ℕ} (S : CliffordSignum m) :
    sAngularDeriv S = angOmegaD (wedge S) :=
  rfl

/-! ### §8: composite actions of two operators (pp. 30–33) -/

/-- **[Bra18, §8.1], p. 30**: `r(rT) = r²T`. -/
theorem section_8_1 {m : ℕ} (T : CliffordDist m) :
    sRadialMul (radialMulD T) = normSqMulD T :=
  sRadialMul_radialMulD T

/-- **[Bra18, §8.2], p. 30**: `r(ωT) = xT`. -/
theorem section_8_2 {m : ℕ} (T : CliffordDist m) : sRadialMul (vee T) = vecMulD T :=
  sRadialMul_vee T

/-- **[Bra18, §8.3], p. 30**: `r(∂_rT) = ET`, for every member of `[∂_rT]`. -/
theorem section_8_3 {m : ℕ} {T : CliffordDist m} {S : CliffordSignum m} (hS : S ∈ radialDerivD T) :
    sRadialMul S = eulerD T :=
  sRadialMul_of_mem_radialDerivD hS

/-- **[Bra18, §8.4], p. 31**: `r(∂_ωT) = xΓT`. -/
theorem section_8_4 {m : ℕ} (T : CliffordDist m) :
    sRadialMul (angularDerivD T) = vecMulD (gammaD T) :=
  sRadialMul_angularDerivD T

/-- **[Bra18, §8.5], p. 31**: `ω(ωT) = −T`. -/
theorem section_8_5 {m : ℕ} (T : CliffordDist m) : sOmega (omegaD T) = -T :=
  sOmega_omegaD T

/-- **[Bra18, §8.6], p. 31**: `ω[∂_rT] = [(ω∂_r)T]`. -/
theorem section_8_6 {m : ℕ} (T : CliffordDist m) : sOmega '' radialDerivD T = radialDiracD T :=
  image_sOmega_radialDerivD T

/-- **[Bra18, §8.7], p. 31**: `ω(∂_ωT) = −ΓT`. -/
theorem section_8_7 {m : ℕ} (T : CliffordDist m) : sOmega (angularDerivD T) = -gammaD T :=
  sOmega_angularDerivD T

/-- **[Bra18, §8.8], pp. 31–32**: `∂_r(∂_rT) = ∂_r²T = [r⁻²E(E − 1)T]`: every member of the
radial derivative of a member of `[∂_rT]` is in `∂_r²T`. -/
theorem section_8_8 {m : ℕ} {T : CliffordDist m} {S : CliffordSignum m} (hS : S ∈ radialDerivD T)
    {R : CliffordDist m} (hR : R ∈ sRadialDeriv S) : R ∈ radialSecondD T :=
  mem_radialSecondD_of_mem_sRadialDeriv hS hR

/-! ### §9: division of (signum)distributions by `r` (pp. 34–44) -/

/-- **[Bra18, Definition 12], p. 34**: `[r⁻¹T] = ω[x⁻¹T] = [x⁻¹T]^∨`. -/
theorem definition_12 {m : ℕ} (T : CliffordDist m) : radialDivD T = vee '' divX T :=
  rfl

/-- **[Bra18, Proposition 6], p. 34**: for a radial `T`, `x⁻¹T`, `r⁻¹T` are uniquely determined:
the class `S + δc` has at most one signum-radial member (`m ≥ 2`), `δc` not being signum-radial,
and so has its image `r⁻¹T` under `vee`. -/
theorem proposition_6 {m : ℕ} (hm : 2 ≤ m) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsSignumRadialD R}.Subsingleton ∧
      (vee '' {R ∈ deltaCoset S | IsSignumRadialD R}).Subsingleton :=
  ⟨subsingleton_deltaCoset_isSignumRadialD hm S,
    subsingleton_image_vee (subsingleton_deltaCoset_isSignumRadialD hm S)⟩

/-- **[Bra18, Proposition 6], p. 34, on the full class of all solutions**: for `m ≥ 2`,
`[x⁻¹T] = {S : xS = T}` has at most one continuous signum-radial member. -/
theorem proposition_6_full {m : ℕ} (hm : 2 ≤ m) (T : CliffordDist m) :
    {S ∈ divX T | IsContinuousD S ∧ IsSignumRadialD S}.Subsingleton :=
  subsingleton_divX_isSignumRadialD hm T

/-- **[Bra18, Proposition 7], p. 35**: for `T` homogeneous of degree `k ≠ −m + 1`, `x⁻¹T` is
uniquely determined, read on the class `S + δc` of Lemma 2: at most one member of degree `k − 1`.
On the full class it fails (`proposition_7_printed`). -/
theorem proposition_7 {m : ℕ} {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (k - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_isHomogeneousD hk S

/-- **[Bra18, Corollary 1], p. 36**: for `T` homogeneous of degree `k` and `xS = T`,
`(ω∂_r)T = −kS` and `(r⁻¹∂_ω)T = ∂T + kS`. -/
theorem corollary_1 {m : ℕ} {T S : CliffordDist m} {k : ℂ} (hh : IsHomogeneousD k T)
    (hS : S ∈ divX T) :
    (-k) • S ∈ radialDiracD T ∧ diracD T + k • S ∈ angularDiracD T :=
  ⟨neg_smul_mem_radialDiracD_of_isHomogeneousD hh hS,
    diracD_add_smul_mem_angularDiracD_of_isHomogeneousD hh hS⟩

/-- **[Bra18, Example 16], p. 37**: `r⁻¹δ = (1/m)ω∂δ = −(1/m)∂_rδ`. -/
theorem example_16 {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ radialDivD (deltaD m) :=
  smul_omegaD_mem_radialDivD_deltaD hm

/-- **[Bra18, Example 16], p. 37**: `x⁻¹(ωδ) = −(1/m)∂_rδ`. -/
theorem example_16_partner {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sDivX (omegaD (deltaD m)) :=
  smul_omegaD_mem_sDivX_omegaD_deltaD hm

/-- **[Bra18, Example 16], p. 37**: `x⁻¹∂^{2ℓ}δ = ∂^{2ℓ+1}δ/(2ℓ + m)` and
`x⁻¹∂^{2ℓ+1}δ = ∂^{2ℓ+2}δ/(2ℓ + 2)`, in the form `x⁻ᵏ∂ⁿδ = ∂ⁿ⁺ᵏδ/(cₙ₊ₖ⋯cₙ₊₁)`. -/
theorem example_16_pow {m : ℕ} (hm : 0 < m) (k n : ℕ) :
    (∏ i ∈ Finset.range k, deltaMulCoeff m (n + k - i))⁻¹ • diracDeltaPow m (n + k) ∈
      divXPow k (diracDeltaPow m n) :=
  mem_divXPow_diracDeltaPow hm k n

/-- **[Bra18, Example 16], p. 37**: the component `(−xⱼ/r²)` of `x⁻¹ = −x/r²`, read as in `dⱼ`
(the class of `−xⱼB`, `r²B = T`): `(−xⱼ/r²)∂^{2ℓ}δ = (1/(2ℓ + m))∂ⱼ∂^{2ℓ}δ`. -/
theorem example_16_coord_even {m : ℕ} (hm : 0 < m) (j : Fin m) (l : ℕ) :
    ∃ B ∈ divNormSq (diracDeltaPow m (2 * l)),
      -coordMulD j B = (1 / ((m : ℂ) + 2 * l)) • coordDerivD j (diracDeltaPow m (2 * l)) :=
  neg_coordMulD_divNormSq_diracDeltaPow_even hm j l

/-- **[Bra18, Example 16], p. 37**: `(−xⱼ/r²)δ = (1/m)∂ⱼδ`. -/
theorem example_16_coord_delta {m : ℕ} (hm : 0 < m) (j : Fin m) :
    ∃ B ∈ divNormSq (deltaD m), -coordMulD j B = (1 / (m : ℂ)) • coordDerivD j (deltaD m) := by
  simpa [diracDeltaPow_zero] using neg_coordMulD_divNormSq_diracDeltaPow_even hm j 0

/-- **[Bra18, Example 16], p. 38**: `xⱼ∂^{2ℓ+3}δ = −∂^{2ℓ+2}δeⱼ + (2ℓ + 2)∂ⱼ∂^{2ℓ+1}δ`. -/
theorem example_16_coordMul_odd {m : ℕ} (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l + 3)) =
      -rmulD (cliffordE j) (diracDeltaPow m (2 * l + 2)) +
        (2 * (l : ℂ) + 2) • coordDerivD j (diracDeltaPow m (2 * l + 1)) :=
  coordMulD_diracDeltaPow_two_mul_add_three j l

/-- **[Bra18, Example 16], p. 38**: `−r⁻²∂^{2ℓ+1}δ = ∂^{2ℓ+3}δ/((2ℓ + 2)(m + 2ℓ + 2))` and
`(−xⱼ/r²)∂^{2ℓ+1}δ = (1/(m + 2ℓ + 2))∂ⱼ∂^{2ℓ+1}δ − 1/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δeⱼ`. -/
theorem example_16_coord_odd {m : ℕ} (j : Fin m) (l : ℕ) :
    ∃ B ∈ divNormSq (diracDeltaPow m (2 * l + 1)),
      -B = (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) • diracDeltaPow m (2 * l + 3) ∧
      -coordMulD j B =
        (1 / ((m : ℂ) + 2 * l + 2)) • coordDerivD j (diracDeltaPow m (2 * l + 1)) -
          (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
            rmulD (cliffordE j) (diracDeltaPow m (2 * l + 2)) :=
  neg_coordMulD_divNormSq_diracDeltaPow_odd j l

/-- **[Bra18, Example 16], p. 38**: the components of `∂^{2ℓ+1}δ`:
`(−xⱼ/r²)∂ₖ∂^{2ℓ}δ = (1/(m + 2ℓ + 2))∂ⱼ∂ₖ∂^{2ℓ}δ = (−xₖ/r²)∂ⱼ∂^{2ℓ}δ` (`j ≠ k`) and
`(−xⱼ/r²)∂ⱼ∂^{2ℓ}δ = (1/(m + 2ℓ + 2))∂ⱼ²∂^{2ℓ}δ − 1/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δ`, through
`r⁻²∂ₖ∂^{2ℓ}δ ∋ −∂ₖ∂^{2ℓ+2}δ/((2ℓ + 2)(m + 2ℓ + 2))`. -/
theorem example_16_coord_components {m : ℕ} (j k : Fin m) (l : ℕ) :
    -(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
        coordDerivD k (diracDeltaPow m (2 * l + 2)) ∈
      divNormSq (coordDerivD k (diracDeltaPow m (2 * l))) ∧
      -coordMulD j (-(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
        coordDerivD k (diracDeltaPow m (2 * l + 2))) =
        (1 / ((m : ℂ) + 2 * l + 2)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l))) -
          if j = k then (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
            diracDeltaPow m (2 * l + 2) else 0 :=
  neg_coordMulD_divNormSq_coordDerivD_diracDeltaPow j k l

/-- **[Bra18, Example 16], p. 38**: `x⁻¹∂ₖ∂^{2ℓ}δ = (1/(m + 2ℓ + 2))∂ₖ∂^{2ℓ+1}δ −
1/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δeₖ`. -/
theorem example_16_divX_components {m : ℕ} (k : Fin m) (l : ℕ) :
    (1 / ((m : ℂ) + 2 * l + 2)) • coordDerivD k (diracDeltaPow m (2 * l + 1)) -
        (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
          rmulD (cliffordE k) (diracDeltaPow m (2 * l + 2)) ∈
      divX (coordDerivD k (diracDeltaPow m (2 * l))) :=
  quot_coordDerivD_diracDeltaPow_mem_divX k l

/-- **[Bra18, Example 17], p. 39**: for `x = U₁` (`m ≥ 1`): `x⁻¹x = 1`, `(ω∂_r)x = −1`,
`(r⁻¹∂_ω)x = −m + 1`, in agreement with `∂x = −m`. -/
theorem example_17 {m : ℕ} (hm : 0 < m) :
    distT m 0 ∈ divX (distU m 1) ∧ -distT m 0 ∈ radialDiracD (distU m 1) ∧
      (-((m : ℂ) - 1)) • distT m 0 ∈ angularDiracD (distU m 1) ∧
      diracD (distU m 1) = -(m : ℂ) • distT m 0 :=
  spherical_actions_distU_one hm

/-- **[Bra18, Example 18], p. 39**: for `x/r^m = U_{1−m}`, `x⁻¹U_{1−m} ∋ 1/r^m + δc`,
`(ω∂_r)U_{1−m} ∋ (m − 1)(1/r^m + c₁δ)`, `(r⁻¹∂_ω)U_{1−m} ∋ −(m − 1)(1/r^m + c₂δ)` and
`∂U_{1−m} = −a_mδ`, for all constants (with the constants written as `δ(m − 1)cᵢ`), with the
signum-partners of [Bra24a, §8.8]. -/
theorem example_18 {m : ℕ} (hm : 0 < m) (c₁ c₂ c : ComplexClifford m) : ((m : ℂ) - 1) • distT m
    (-(m : ℂ)) + rmulD c₁ (deltaD m) ∈ radialDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • distT m
    (-(m : ℂ)) + rmulD c₂ (deltaD m) ∈ angularDiracD (distU m (1 - m)) ∧ diracD (distU m (1 - m)) =
    -((sphereArea m : ℝ) : ℂ) • deltaD m ∧ ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈
    signumDiracD (distU m (1 - m)) ∧ -((m : ℂ) - 1) • signumU m (-(m : ℂ)) - omegaD
    (rmulD c₁ (deltaD m)) ∈ signumPartnerSet radialDiracD (signumT m (1 - m)) ∧
    (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracPartnerD (signumT m (1 - m)) ∧ sDirac
    (signumT m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∧ -((m : ℂ) - 1) • signumU m
    (-(m : ℂ)) - omegaD (rmulD c (deltaD m)) ∈ sDiracClass (signumT m (1 - m)) :=
  dirac_distU_signumT_one_sub hm c₁ c₂ c

/-- **[Bra18, Example 18], p. 39, the entanglement condition**: the representatives
`(m − 1)(1/r^m + c₁δ)`, `−(m − 1)(1/r^m + c₂δ)` add up to `∂U_{1−m} = −a_mδ` if and only if
`(m − 1)(c₁ − c₂) = −a_m`. -/
theorem example_18_entanglement {m : ℕ} (c₁ c₂ : ComplexClifford m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD (((m : ℂ) - 1) • c₁) (deltaD m) +
        (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD (-((m : ℂ) - 1) • c₂) (deltaD m)) =
        diracD (distU m (1 - m)) ↔
      ((m : ℂ) - 1) • (c₁ - c₂) = -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  rw [entanglement_distU_one_sub, smul_sub, neg_smul, ← sub_eq_add_neg]

/-- **[Bra18, Remark 14], p. 39**: the signum-pair `[x⁻¹, x⁻¹]` defines `x⁻¹` on
signumdistributions. -/
theorem remark_14 {m : ℕ} (S : CliffordSignum m) : sDivX S = signumPartnerSet divX S :=
  rfl

/-- **[Bra18, Definition 13], p. 40**: `[r⁻¹ˢU] = [x⁻¹ωˢU] = −[x⁻¹ˢU^∧]`. -/
theorem definition_13 {m : ℕ} (S : CliffordSignum m) :
    sRadialDiv S = (fun R => -R) '' divX (wedge S) :=
  rfl

/-- **[Bra18, Definition 14 (i)], p. 40**: a distribution is signum-radial when `T^∨ = ωT` is
radial, `T = ωf(r)`, read through the spherical Dirac operator: `ΓT = (m − 1)T`. -/
theorem definition_14 {m : ℕ} (T : CliffordDist m) :
    IsSignumRadialD T ↔ gammaD T = ((m : ℂ) - 1) • T :=
  Iff.rfl

/-- **[Bra18, Definition 14 (ii)], p. 40**: a signumdistribution is signum-radial when its
associated distribution is radial. -/
theorem definition_14_signum {m : ℕ} (S : CliffordSignum m) :
    IsSignumRadial S ↔ IsRadialD (wedge S) :=
  Iff.rfl

/-- **[Bra18, Example 19], p. 40**: `x^{2ℓ+1} = (−1)^ℓ U_{2ℓ+1}` is signum-radial, and
`ˢx^{2ℓ+1}`, with `(ˢx^{2ℓ+1})^∧ = (−1)^ℓ r^{2ℓ+1}` radial, is signum-radial: `ΓU_λ = (m − 1)U_λ`
and `ˢU_λ` is signum-radial for every `λ`. -/
theorem example_19 {m : ℕ} (l : ℕ) :
    IsSignumRadialD (distU m (2 * l + 1)) ∧ IsSignumRadial (signumU m (2 * l + 1)) :=
  ⟨gammaD_distU _, isSignumRadial_signumU _⟩

/-- **[Bra18, Proposition 8 (i)], p. 40**: for a signum-radial `T`, `∂_ωT = (m − 1)ωT`, whence
`ΓT = (m − 1)T` (the reading of Definition 14). -/
theorem proposition_8_i {m : ℕ} {T : CliffordDist m} (h : IsSignumRadialD T) :
    angularDerivD T = ((m : ℂ) - 1) • vee T ∧ gammaD T = ((m : ℂ) - 1) • T :=
  ⟨angularDerivD_of_isSignumRadialD h, h⟩

/-- **[Bra18, Proposition 8 (ii)], p. 40**: for a signum-radial `ˢU`, `ΓˢU = (m − 1)ˢU`. -/
theorem proposition_8_ii {m : ℕ} {S : CliffordSignum m} (h : IsSignumRadial S) :
    sGamma S = ((m : ℂ) - 1) • S :=
  sGamma_of_isSignumRadial h

/-- **[Bra18, Corollary 2 (i)], p. 41**: `ω∂_ω = −Γ` and `∂_ωω = (1 − m) + Γ` keep a radial and a
signum-radial distribution so. -/
theorem corollary_2_i {m : ℕ} {T : CliffordDist m} :
    (IsRadialD T → IsRadialD (-gammaD T) ∧ IsRadialD (angOmegaD T)) ∧
      (IsSignumRadialD T → IsSignumRadialD (-gammaD T) ∧ IsSignumRadialD (angOmegaD T)) :=
  isRadialD_isSignumRadialD_gammaD_angOmegaD

/-- **[Bra18, Corollary 2 (ii)], p. 41**: `∂_ω` turns a radial distribution into `0` and a
signum-radial one into the radial signumdistribution `(m − 1)ωT`. -/
theorem corollary_2_ii {m : ℕ} {T : CliffordDist m} :
    (IsRadialD T → angularDerivD T = 0) ∧
      (IsSignumRadialD T → IsRadialSignum (angularDerivD T)) :=
  angularDerivD_of_isRadialD_isSignumRadialD

/-- **[Bra18, Proposition 9], p. 42**: for a signum-radial `ˢU`,
`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)ˢU = 0` and `∂_ωωˢU = 0`. -/
theorem proposition_9 {m : ℕ} {S : CliffordSignum m} (h : IsSignumRadial S) :
    (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracD S ∧ angularDerivD (sOmega S) = 0 :=
  ⟨zero_mem_signumPartnerSet_angularDiracD h, angularDerivD_sOmega_of_isSignumRadial h⟩

/-- **[Bra18, Proposition 9], p. 42**: for a signum-radial `ˢU`, `x⁻¹ˢU`, `r⁻¹ˢU`, `(ω∂_r)ˢU`,
`∂_rˢU` are uniquely determined: uniqueness passes from the radial `ˢU^∧` to the partner classes. -/
theorem proposition_9_unique {m : ℕ} {A : Set (CliffordDist m)} (h : A.Subsingleton) :
    (vee '' A).Subsingleton :=
  subsingleton_image_vee h

/-- **[Bra18, Corollary 3], p. 42**: for a signum-radial `ˢU`, `DˢU = (ω∂_r)ˢU`. -/
theorem corollary_3 {m : ℕ} {S : CliffordSignum m} (h : IsSignumRadial S) :
    sDirac S ∈ signumPartnerSet radialDiracD S :=
  sDirac_mem_signumPartnerSet_radialDiracD h

/-- **[Bra18, Proposition 10], p. 42**: for `ˢU` homogeneous of degree `k ≠ −m + 1`, the classes
`x⁻¹ˢU`, `r⁻¹ˢU`, `(ω∂_r)ˢU`, … are uniquely determined: on the class `S + δc` of the associated
distribution, through `vee`. -/
theorem proposition_10 {m : ℕ} {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    (vee '' {R ∈ deltaCoset S | IsHomogeneousD (k - 1) R}).Subsingleton :=
  subsingleton_image_vee (subsingleton_deltaCoset_isHomogeneousD hk S)

/-- **[Bra18, Remark 16], p. 42**: for a signum-radial `T`, `r⁻¹T` is not uniquely determined: with
a radial `S ∈ x⁻¹T`, `S` and `S + δ` are both radial members of the class `S + δc`. -/
theorem remark_16 {m : ℕ} {S : CliffordDist m} (h : IsRadialD S) :
    S ∈ deltaCoset S ∧ S + rmulD 1 (deltaD m) ∈ deltaCoset S ∧ IsRadialD S ∧
      IsRadialD (S + rmulD 1 (deltaD m)) ∧ S ≠ S + rmulD 1 (deltaD m) :=
  radial_members_deltaCoset h

/-- **[Bra18, Example 20], p. 44**: `∂(ωδ) = (1/m)ω∂δ`. -/
theorem example_20 {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sDiracClass (omegaD (deltaD m)) :=
  smul_omegaD_mem_sDiracClass hm

/-! ### §10: the `F`-operator (pp. 45–46) -/

/-- **[Bra18, Definition 15], p. 45**: `F = D + r⁻¹∂_ω = ω∂_r + (m − 1)r⁻¹ω = −x⁻¹(E + (m − 1))`. -/
theorem definition_15 {m : ℕ} (T : CliffordDist m) :
    fOperatorD T = divX (-(eulerD T + ((m : ℂ) - 1) • T)) :=
  rfl

/-- **[Bra18, §10], p. 45**: `F` is signum-invariant, `−ωFω = F`. -/
theorem section_10_invariant {m : ℕ} (S : CliffordSignum m) :
    signumPartnerSet fOperatorD S = sFOperator S :=
  signumPartnerSet_fOperatorD S

/-- **[Bra18, §10 (i)], p. 45**: for a radial `T`, `FT = DT`. -/
theorem section_10_i {m : ℕ} {T : CliffordDist m} (h : IsRadialD T) :
    fOperatorD T = signumDiracD T :=
  fOperatorD_eq_signumDiracD_of_isRadialD h

/-- **[Bra18, §10 (ii)], p. 45**: for a signum-radial `T`, `FT = ∂T`. -/
theorem section_10_ii {m : ℕ} {T : CliffordDist m} (h : IsSignumRadialD T) :
    diracD T ∈ fOperatorD T :=
  diracD_mem_fOperatorD_of_isSignumRadialD h

/-- **[Bra18, §10], p. 45**: `Fδ = Dδ = (1/m)∂δ`. -/
theorem section_10_delta {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ fOperatorD (deltaD m) :=
  inv_smul_diracDeltaPow_one_mem_fOperatorD hm

/-- **[Bra18, §10], p. 45**: `F(ωδ) = ∂(ωδ) = (1/m)ω∂δ = −(1/m)∂_rδ`. -/
theorem section_10_omega {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sFOperator (omegaD (deltaD m)) :=
  smul_omegaD_mem_sFOperator hm

/-- **[Bra18, §10], p. 45**: `−F² = ∂_r² + 2(m − 1)r⁻¹∂_r + (m − 1)(m − 2)r⁻²`. -/
theorem section_10_sq {m : ℕ} {T B C : CliffordDist m} (hB : B ∈ fOperatorD T)
    (hC : C ∈ fOperatorD B) :
    -C ∈ divNormSq (eulerD (eulerD T) - eulerD T + (2 * ((m : ℂ) - 1)) • eulerD T +
      (((m : ℂ) - 1) * ((m : ℂ) - 2)) • T) :=
  neg_mem_divNormSq_of_mem_fOperatorD hB hC

/-- **[Bra18, §10], p. 46**: `F²δ = (1/m)∂²δ`: `F((1/m)∂δ) ∋ −(1/m)Δδ`. -/
theorem section_10_sq_delta {m : ℕ} :
    -(((1 : ℂ) / m) • lapD (deltaD m)) ∈ fOperatorD (((1 : ℂ) / m) • diracDeltaPow m 1) :=
  neg_smul_lapD_mem_fOperatorD

/-! ### §11: division of (signum)distributions by `r²` (pp. 47–50) -/

/-- **[Bra18, §11], p. 47**: for `T` radial and homogeneous of degree `k ≠ −m + 2`, `r⁻²T`
is uniquely determined: the class `S + δc + Σⱼ∂ⱼδcⱼ` has at most one radial member of degree
`k − 2` (`m ≥ 2`). -/
theorem section_11_radial {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isRadialD hm hk S

/-- **[Bra18, §11], p. 47, on the full class of all solutions**: at most one continuous radial
member of degree `k − 2`. -/
theorem section_11_radial_full {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton :=
  subsingleton_divNormSq_isRadialD hm hk T

/-- **[Bra18, §11], p. 48**: for `T` signum-radial and homogeneous of degree `k ≠ −m + 1`,
`r⁻²T` is uniquely determined: at most one signum-radial member of degree `k − 2` (`m ≥ 2`). -/
theorem section_11_signum_radial {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsSignumRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isSignumRadialD hm hk S

/-- **[Bra18, §11], p. 48, on the full class of all solutions**: at most one continuous
signum-radial member of degree `k − 2`. -/
theorem section_11_signum_radial_full {m : ℕ} (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton :=
  subsingleton_divNormSq_isSignumRadialD hm hk T

/-- **[Bra18, Example 21], p. 50**: `∂_r²δ = ½(m + 1)Δδ`. -/
theorem example_21 {m : ℕ} :
    (((m : ℂ) + 1) / 2) • lapD (deltaD m) ∈ radialSecondD (deltaD m) :=
  half_lapD_deltaD_mem_radialSecondD

/-- **[Bra18, Example 21], p. 50**: `r⁻¹∂_rδ = −½Δδ`. -/
theorem example_21_first {m : ℕ} :
    (-(1 / 2 : ℂ)) • lapD (deltaD m) ∈ radialFirstOverRD (deltaD m) :=
  neg_half_lapD_deltaD_mem_radialFirstOverRD

/-- **[Bra18, Example 21], p. 50**: `r⁻²δ = (1/2m)Δδ`. -/
theorem example_21_divNormSq {m : ℕ} (hm : 0 < m) :
    ((1 : ℂ) / (2 * m)) • lapD (deltaD m) ∈ divNormSq (deltaD m) := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mem_divNormSq, map_smul, normSqMulD_lapD_deltaD, smul_smul,
    show (1 : ℂ) / (2 * m) * (2 * m) = 1 by field_simp, one_smul]

/-- **[Bra18, Example 21], p. 50**: `Zδ = (∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*)δ = (m + 1)/(2m)Δδ`. -/
theorem example_21_Z {m : ℕ} (hm : 0 < m) : (((m : ℂ) + 1) / 2) • lapD (deltaD m) +
    ((m : ℂ) - 1) • ((-(1 / 2 : ℂ)) • lapD (deltaD m)) +
      (-((m : ℂ) - 1) / (2 * m)) • lapD (deltaD m) = (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) := by
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← smul_assoc, ← add_smul, ← add_smul]; congr 1; field_simp; ring

/-! ### §12: the operators `xⱼ` and `ωⱼ` (pp. 51–52) -/

/-- **[Bra18, Example 22 (ii)], p. 51**: `ωⱼx = ωxⱼ`, at `λ = 1`: `ωⱼU_λ ∋ xⱼˢU_{λ−1}`. -/
theorem example_22_ii {m : ℕ} (j : Fin m) (s : ℂ) : sCoordMul j
    (signumU m (s - 1)) ∈ omegaCoordD j (distU m s) :=
  sCoordMul_signumU_mem_omegaCoordD j s

/-- **[Bra18, Example 22 (iii)], p. 51**: `ωⱼr = ˢxⱼ`, at `λ = 1`: `ωⱼT_λ ∋ xⱼˢT_{λ−1}`. -/
theorem example_22_iii {m : ℕ} (j : Fin m) (s : ℂ) : sCoordMul j (signumT m (s - 1)) ∈ omegaCoordD j
    (distT m s) :=
  sCoordMul_signumT_mem_omegaCoordD j s

/-- **[Bra18, Example 23], p. 51**: `ωₖωⱼr = ωⱼωₖr`, at `λ = 1`: `ωₖωⱼT_λ ∋ xₖxⱼT_{λ−2}`. -/
theorem example_23 {m : ℕ} (j k : Fin m) (s : ℂ) : sCoordMul j
    (signumT m (s - 1)) ∈ omegaCoordD j (distT m s) ∧ coordMulD k (coordMulD j (distT m (s - 2))) ∈
    sOmegaCoord k (sCoordMul j (signumT m (s - 1))) :=
  omegaCoord_omegaCoord_distT j k s

/-- **[Bra18, Example 22 (i)], p. 51**: `ωⱼxₖ = ωₖxⱼ`, at `λ = 1`: `ωⱼ(xₖT_{λ−1})` and
`ωₖ(xⱼT_{λ−1})` both contain `xₖxⱼˢT_{λ−2}`. -/
theorem example_22_i {m : ℕ} (j k : Fin m) (s : ℂ) :
    sCoordMul k (sCoordMul j (signumT m (s - 2))) ∈ omegaCoordD j (coordMulD k (distT m (s - 1))) ∧
      sCoordMul k (sCoordMul j (signumT m (s - 2))) ∈
        omegaCoordD k (coordMulD j (distT m (s - 1))) :=
  ⟨sCoordMul_sCoordMul_signumT_mem_omegaCoordD j k s,
    sCoordMul_comm j k _ ▸ sCoordMul_sCoordMul_signumT_mem_omegaCoordD k j s⟩

/-- **[Bra18, Example 23], p. 51**: `ωₖ(ˢr ωⱼω) = ωⱼωₖx`, at `λ = 1`: `ωⱼU_λ ∋ xⱼˢU_{λ−1}` and
`ωₖ(xⱼˢU_{λ−1}) ∋ xₖxⱼU_{λ−2}` (`ωⱼ²x` for `k = j`). -/
theorem example_23_vector {m : ℕ} (j k : Fin m) (s : ℂ) :
    sCoordMul j (signumU m (s - 1)) ∈ omegaCoordD j (distU m s) ∧
      coordMulD k (coordMulD j (distU m (s - 2))) ∈
        sOmegaCoord k (sCoordMul j (signumU m (s - 1))) :=
  omegaCoord_omegaCoord_distU j k s

/-! ### §13: cartesian derivatives of signumdistributions (pp. 53–55) -/

/-- **[Bra18, Definition 16], p. 53**: `dⱼ = ω∂ⱼ(−ω)`, the signum-partner of `∂ⱼ`. -/
theorem definition_16 {m : ℕ} (j : Fin m) : sCoordDeriv j = signumPartner (coordDerivD j) :=
  rfl

/-- **[Bra18, Definition 16], p. 53**: on distributions `dⱼ = (1/x)eⱼ − xⱼ/r² + ∂ⱼ`, the class of
`A − xⱼB + ∂ⱼT` over `xA = eⱼT`, `r²B = T`. -/
theorem definition_16_distribution {m : ℕ} (j : Fin m) (T : CliffordDist m) :
    dCoordD j T = {R | ∃ A ∈ divX (lmulD (cliffordE j) T), ∃ B ∈ divNormSq T,
      R = A - coordMulD j B + coordDerivD j T} :=
  rfl

/-- **[Bra18, §13], p. 54**: the signum-pair `[dⱼ, ∂ⱼ]` defines `∂ⱼ` on
signumdistributions, a class. -/
theorem section_13_class {m : ℕ} (j : Fin m) (S : CliffordSignum m) :
    sCoordDerivClass j S = signumPartnerSet (dCoordD j) S :=
  rfl

/-- **[Bra18, Proposition 11], p. 53**: `Σⱼ eⱼdⱼ = (m − 1)x⁻¹ + ∂` on distributions:
`∂T = Σⱼ eⱼRⱼ − (m − 1)C` with `Rⱼ ∈ dⱼT`, `C ∈ [x⁻¹T]`. -/
theorem proposition_11 {m : ℕ} {T B : CliffordDist m} (hB : B ∈ divNormSq T) : ∃ R : Fin m →
    CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧ ∃ C ∈ divX T, diracD T = ∑ j, lmulD (cliffordE j)
    (R j) - ((m : ℂ) - 1) • C :=
  diracD_eq_sum_dCoordD_sub_divX hB

/-- **[Bra18, Proposition 11], p. 53**: `Σⱼ eⱼdⱼ = −2x⁻¹E − D` on distributions:
`−Σⱼ eⱼRⱼ − 2C ∈ DT`. -/
theorem proposition_11_D {m : ℕ} {T B C : CliffordDist m} (hB : B ∈ divNormSq T)
    (hC : C ∈ divX (eulerD T)) : ∃ R : Fin m → CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧ -∑ j,
    lmulD (cliffordE j) (R j) - (2 : ℂ) • C ∈ signumDiracD T :=
  neg_sum_dCoordD_sub_mem_signumDiracD hB hC

/-- **[Bra18, Example 24], p. 54**: `∂ⱼω = (1/r)eⱼ − (1/r)ωⱼω`, at `λ = 0` (`m ≥ 2`):
`∂ⱼU_λ = T_{λ−1}eⱼ + (λ − 1)xⱼU_{λ−2}`. -/
theorem example_24 {m : ℕ} {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) (j : Fin m) :
    coordDerivD j (distU m s) = rmulD (cliffordE j) (distT m (s - 1)) + (s - 1) • coordMulD j
    (distU m (s - 2)) :=
  coordDerivD_distU hs j

/-- **[Bra18, Example 25], p. 54**: `dⱼδ = (1/m)∂δeⱼ + (m + 1)/m ∂ⱼδ`, a member of the class
`dⱼδ` of Definition 16. -/
theorem example_25 {m : ℕ} (hm : 0 < m) (j : Fin m) :
    rmulD (cliffordE j) (((1 : ℂ) / m) • diracDeltaPow m 1) +
      (((m : ℂ) + 1) / m) • coordDerivD j (deltaD m) ∈ dCoordD j (deltaD m) :=
  mem_dCoordD_deltaD hm j

/-- **[Bra18, Example 25], p. 54**: `dⱼ∂ₖδ = (1/(m + 2))∂ₖ∂δeⱼ − ½(1/(m + 2))∂²δeₖeⱼ +
((m + 3)/(m + 2))∂ⱼ∂ₖδ = −(1/(m + 2))eⱼ∂ₖ∂δ + ½(1/(m + 2))∂²δeⱼeₖ + ((m + 1)/(m + 2))∂ⱼ∂ₖδ`
(`j ≠ k`) and `dⱼ∂ⱼδ = (1/(m + 2))∂ⱼ∂δeⱼ + ((m + 3)/(m + 2))∂ⱼ²δ = −(1/(m + 2))eⱼ∂ⱼ∂δ +
((m + 1)/(m + 2))∂ⱼ²δ`, members of the classes. -/
theorem example_25_first {m : ℕ} (j k : Fin m) :
    (1 / ((m : ℂ) + 2)) • rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) -
        (if j = k then 0 else (1 / 2 * (1 / ((m : ℂ) + 2))) •
          rmulD (cliffordE k * cliffordE j) (diracDeltaPow m 2)) +
        (((m : ℂ) + 3) / ((m : ℂ) + 2)) • coordDerivD j (coordDerivD k (deltaD m)) ∈
      dCoordD j (coordDerivD k (deltaD m)) ∧
    (1 / ((m : ℂ) + 2)) • rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) -
        (if j = k then 0 else (1 / 2 * (1 / ((m : ℂ) + 2))) •
          rmulD (cliffordE k * cliffordE j) (diracDeltaPow m 2)) +
        (((m : ℂ) + 3) / ((m : ℂ) + 2)) • coordDerivD j (coordDerivD k (deltaD m)) =
      -(1 / ((m : ℂ) + 2)) • lmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) +
        (if j = k then 0 else (1 / 2 * (1 / ((m : ℂ) + 2))) •
          rmulD (cliffordE j * cliffordE k) (diracDeltaPow m 2)) +
        (((m : ℂ) + 1) / ((m : ℂ) + 2)) • coordDerivD j (coordDerivD k (deltaD m)) :=
  mem_dCoordD_coordDerivD_deltaD j k

/-- **[Bra18, Example 25], pp. 54–55**: `dⱼ∂ₖΔˡδ = (−1)ˡ(1/(m + 2ℓ + 2))∂ₖ∂^{2ℓ+1}δeⱼ +
(−1)^{ℓ+1}1/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δeₖeⱼ + (−1)ˡ((m + 2ℓ + 3)/(m + 2ℓ + 2))∂ⱼ∂ₖ∂^{2ℓ}δ`
(`j ≠ k`) and `dⱼ∂ⱼΔˡδ = (−1)ˡ(1/(m + 2ℓ + 2))∂ⱼ∂^{2ℓ+1}δeⱼ +
(−1)ˡ((m + 2ℓ + 3)/(m + 2ℓ + 2))∂ⱼ²∂^{2ℓ}δ`, members of the classes. -/
theorem example_25_general {m : ℕ} (j k : Fin m) (l : ℕ) :
    ((-1 : ℂ) ^ l * (1 / ((m : ℂ) + 2 * l + 2))) •
          rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 1))) +
        (if j = k then 0 else ((-1 : ℂ) ^ (l + 1) *
          (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2)))) •
            rmulD (cliffordE k * cliffordE j) (diracDeltaPow m (2 * l + 2))) +
        ((-1 : ℂ) ^ l * (((m : ℂ) + 2 * l + 3) / ((m : ℂ) + 2 * l + 2))) •
          coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l))) ∈
      dCoordD j (coordDerivD k (lapD^[l] (deltaD m))) :=
  mem_dCoordD_coordDerivD_lapD_iterate_deltaD j k l

/-! ### §14: the angular derivatives `∂_{ωⱼ}` (pp. 57–58) -/

/-- **[Bra18, Definition 17, Remark 19 (i)], p. 57**: `∂_{ωⱼ}T = {∂_ωT}ⱼ = r∂ⱼT − ωⱼET`,
the class over `ωⱼET`. -/
theorem definition_17 {m : ℕ} (j : Fin m) (T : CliffordDist m) :
    angularDerivCoordD j T =
      (fun S => radialMulD (coordDerivD j T) - S) '' omegaCoordD j (eulerD T) :=
  rfl

/-- **[Bra18, Remark 19 (i)], p. 57**: `∂_ωT = r∂T − ωET`, from `−ΓT = x∂T + ET`. -/
theorem remark_19 {m : ℕ} (T : CliffordDist m) : angularDerivD T = radialMulD (diracD T) - omegaD
    (eulerD T) :=
  angularDerivD_eq T

/-- **[Bra18, Example 26], p. 58**: `∂_{ωⱼ}δ = 0`. -/
theorem example_26 {m : ℕ} (j : Fin m) : (0 : CliffordSignum m) ∈ angularDerivCoordD j
    (deltaD m) :=
  zero_mem_angularDerivCoordD_deltaD j

/-! ### Errata -/

/-- **[Bra18, Lemma 2], p. 8**, as printed: `x⁻¹T = S + δc` for any `S` with `xS = T`, i.e. every
solution of `xS = T` differs from `S` by some `δc`. It fails for `m ≥ 2`: `x` has a null-solution
that is no `δc`, `e₁∂₂δ + e₂∂₁δ`; the proof divides by `r²` with only the constants `δc₀`,
`∂ⱼδc₁ⱼ`. -/
theorem lemma_2_printed {m : ℕ} (hm : 2 ≤ m) : ∃ S : CliffordDist m, vecMulD S = 0 ∧ ∀ c :
    ComplexClifford m, S ≠ rmulD c (deltaD m) :=
  exists_vecMulD_eq_zero_ne_deltaD hm

/-- **[Bra18, Example 2], p. 9, and Proposition 7, p. 35**, as printed, read on the full class
`[x⁻¹T] = {S : xS = T}`: "division of the delta distribution by `x` leads to the uniquely
determined result `x⁻¹δ = (1/m)∂δ`", and for `T` homogeneous of degree `k ≠ −m + 1`, `x⁻¹T` is
uniquely determined among the homogeneous distributions of degree `k − 1`. Both fail for `m ≥ 2`:
`(1/m)∂δ` and `(1/m)∂δ + e₁∂₂δ + e₂∂₁δ` solve `xS = δ` and are homogeneous of degree `−m − 1`. -/
theorem example_2_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → ∀ T : CliffordDist
    m, IsHomogeneousD k T → {S ∈ divX T | IsHomogeneousD (k - 1) S}.Subsingleton :=
  not_subsingleton_divX_homogeneous hm

/-- **[Bra18, Remark 3], p. 20, and §11, p. 47**, as printed, read on the full class
`[r⁻²T] = {S : r²S = T}`: for `T` homogeneous of degree `k ≠ −m + 1, −m + 2`, `r⁻²T` (and so
`∂_r²T`, `r⁻¹∂_rT`, `r⁻²Δ*T`) is uniquely determined among the homogeneous distributions of degree
`k − 2`. It fails for `m ≥ 2`: `−(1/2m)∂²δ` and `−(1/2m)∂²δ + ∂₁∂₂δ` both solve `r²S = δ`. -/
theorem remark_3_printed {m : ℕ} (hm : 2 ≤ m) : ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → k ≠ -(m : ℂ) + 2
    → ∀ T : CliffordDist m, IsHomogeneousD k T →
    {S ∈ divNormSq T | IsHomogeneousD (k - 2) S}.Subsingleton :=
  not_subsingleton_divNormSq_homogeneous hm

/-- **[Bra18, §1], p. 4**, as printed: "it becomes clear why even order derivatives with respect to
`r` of the delta-distribution and of a standard distribution in general, are well-defined instead.
Indeed, we have e.g. `⟨∂_r^{2ℓ}T(r, ω), Ξ⟩ = ⟨T(r, ω), ∂_r^{2ℓ}Ξ⟩` where now `∂_r^{2ℓ}Ξ` belongs to
`D_E(ℝ × S^{m−1})` which enables restriction to test functions in `V` in an unambiguous way", read:
two spherical representations of the same distribution have the same `∂_r^{2ℓ}` on `V`. It fails
for `m ≥ 2` at `ℓ = 1`: for `δ`, Example 1's representation gives `⟨∂_r²T, φ̃⟩ = (1/m)Δφ(0)`, the
evaluation at `(0, e₁)` gives `∂₁²φ(0)`, and these differ at `φ = x₂²χ`, `χ = 1` near `0`;
`∂_r²φ̃` is even, but not in `V`. -/
theorem section_1_p4_printed {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∀ (R₁ R₂ : polarSmooth m →ₗ[ℝ] ℝ), IsSphericalRep R₁ (deltaLinear m) →
      IsSphericalRep R₂ (deltaLinear m) → ∀ φ : 𝓓(euclideanOpens m, ℝ),
        sphericalRepDeriv 2 R₁ (polarTest m φ) = sphericalRepDeriv 2 R₂ (polarTest m φ) := by
  intro h
  obtain ⟨R₁, R₂, h₁, h₂, φ, hne⟩ := exists_sphericalRepDeriv_two_ne hm
  exact hne (h R₁ R₂ h₁ h₂ φ)

end CliffordAnalysis.Bra18
