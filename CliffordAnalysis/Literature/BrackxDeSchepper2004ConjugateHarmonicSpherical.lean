/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.SphericalConjugatePotential

/-!
# [BDeS04]: Conjugate harmonic functions in Euclidean space: a spherical approach

F. Brackx and H. De Schepper, "Conjugate harmonic functions in Euclidean space: a spherical
approach," preprint for *Computational Methods and Function Theory*, 19 pp. (the year from the
papers citing it as a preprint of 2004).

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`), the Dirac
operator `∂ₓ` (`smoothDirac`), the Laplacian `Δ` (`smoothLaplacian`), the Euler operator
`E = ∑ xⱼ∂ⱼ` (`smoothEuler`) and the spherical Dirac operator `Γ = −x∂ₓ − E` (`smoothAngular`),
on smooth functions.

Where the formal statement departs from the paper:

* the operator identities are stated on smooth functions on `ℝᵐ`, `r² = |x|²`;
* in Example 3 the harmonic `u = r^k Y_k(ω)` is any smooth harmonic function positively homogeneous
  of degree `k`, Clifford-valued, `m + k − 2 ≠ 0`, and `u = Y_k(ω)/r^{m+k−2}` any smooth harmonic
  function in `ℝᵐ ∖ {0}` positively homogeneous of degree `−(m + k − 2)`, `k ≠ 0`; the outer case is
  printed `f = u + Γ[u]/k = (1/k)(k + Γ)[r^k Y_k(ω)]`, read as `u + Γ[u]/k`;
* the paper numbers its results consecutively (Lemma 1, Theorem 2, Definitions 3–4, Theorem 3,
  Corollary 4, Examples 1–4); the commutation of `E` and `Γ` and `∂ₓE − E∂ₓ = ∂ₓ` are in the text of
  §3;
* in Theorem 3 and Corollary 4 a radially normal domain with constant `c > 0` is an open `Ω` not
  containing `0` that contains with each `x = rω` the radial segment from `cω` to `x`; a real
  function is read in `ℝ_{0,m}` through `algebraMap`; `Δ*` is `Γ(m − 2 − Γ)` (the paper's (4));
  `C(ω)` is a `C^∞` function on `ℝᵐ ∖ {0}` homogeneous of degree `0`, with (5) required on `Ω`;
  `h` is `sphericalConjugatePotential u C c`, `w = −Γ[h]`, and the values of `w` in `W` are
  bivectors; `u` is assumed `C²`, its smoothness being proved;
* not stated: Theorem 2, which recalls [BDS02, Theorem 1]
  (`Literature/BrackxEtAl2002ConjugateHarmonic.lean`), Definitions 3–4, Examples 1, 2 and 4, and
  §7 (the complex plane revisited).

Each declaration's docstring gives the page. This file is [BDeS04]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BDeS04

variable {m : ℕ}

local notation "𝔞" => algebraMap ℝ (EuclideanCliffordAlgebra m)

/-- **[BDeS04, Lemma 1], p. 6**: `r² Δ = (E + Γ)(m − 2 + E − Γ)`. -/
theorem lemma_1 {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      smoothEuler (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x +
        smoothAngular (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x :=
  euclideanNormSq_smul_smoothLaplacian hf x

/-- **[BDeS04, Lemma 1], p. 6**, the other order: `r² Δ = (m − 2 + E − Γ)(E + Γ)`. -/
theorem lemma_1_symm {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      ((m : ℝ) - 2) • (smoothEuler f x + smoothAngular f x) +
        smoothEuler (fun y => smoothEuler f y + smoothAngular f y) x -
        smoothAngular (fun y => smoothEuler f y + smoothAngular f y) x :=
  euclideanNormSq_smul_smoothLaplacian' hf x

/-- **[BDeS04, §3], p. 5**: `E` and `Γ` are commuting operators. -/
theorem section_3_commute {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    smoothEuler (smoothAngular f) x = smoothAngular (smoothEuler f) x :=
  smoothEuler_smoothAngular hf x

/-- **[BDeS04, §3], p. 6**: `∂ₓ E − E ∂ₓ = ∂ₓ`. -/
theorem section_3_dirac_euler {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    smoothEuler (smoothDirac f) x = smoothDirac (smoothEuler f) x - smoothDirac f x :=
  smoothEuler_smoothDirac hf x

/-- **[BDeS04, Example 3], p. 14**: for `u = r^k Y_k(ω)` harmonic and homogeneous of degree
`k`, `f = u − Γ[u]/(m + k − 2) = (1/(m + k − 2))(m + k − 2 − Γ)[u]` is monogenic, an inner
spherical monogenic of degree `k`. -/
theorem example_3 {u : EuclideanPoint m → EuclideanCliffordAlgebra m} (hu : CliffordSmooth u)
    (hΔ : ∀ x, smoothLaplacian u x = 0) {k : ℝ}
    (hhom : ∀ x, ∀ t : ℝ, 0 < t → u (t • x) = t ^ k • u x) (hk : (m : ℝ) + k - 2 ≠ 0)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => u y - ((m : ℝ) + k - 2)⁻¹ • smoothAngular u y) x = 0 :=
  smoothDirac_sub_smoothAngular_div_eq_zero hu hΔ hhom hk x

/-- **[BDeS04, Example 3], p. 15**: for `u = Y_k(ω)/r^{m+k−2}` harmonic in `ℝᵐ ∖ {0}` and
homogeneous of degree `−(m + k − 2)`, `f = u + Γ[u]/k` is monogenic there, an outer spherical
monogenic. -/
theorem example_3_outer {u : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hu : CliffordSmoothOn u {x | x ≠ 0}) (hΔ : ∀ x, x ≠ 0 → smoothLaplacian u x = 0) {k : ℝ}
    (hk : k ≠ 0)
    (hhom : ∀ x, x ≠ 0 → ∀ t : ℝ, 0 < t → u (t • x) = t ^ (-((m : ℝ) + k - 2)) • u x)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => u y + k⁻¹ • smoothAngular u y) x = 0 :=
  smoothDirac_add_smoothAngular_div_eq_zero hu hΔ hk hhom hx

/-- **[BDeS04, Theorem 3], pp. 9–10**: let `Ω` be open and radially normal and `u` real-valued
harmonic in `Ω`; if `C(ω)` is a real-valued `C^∞` function with `Δ*C(ω) = −c^{m−1}(∂_r u)_{r=c}`
and `h(rω) = r^{2−m}(∫_c^r ρ^{m−3} u(ρω) dρ + C(ω))`, then (i) `h` is harmonic in `Ω`;
(ii) `w = −Γ[h]` is a `W`-valued harmonic function in `Ω`; (iii) `f = u + w = (E − Γ + m − 2)[h]`
is monogenic in `Ω`. -/
theorem theorem_3 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint m → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (u y)) x = 0)
    {C : EuclideanPoint m → ℝ} (hC : ContDiffOn ℝ ∞ C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x)
    (h5 : ∀ x ∈ Ω, smoothLaplaceBeltrami (fun y => 𝔞 (C y)) x =
      𝔞 (-(c ^ (m - 1) * radialDeriv u ((c / euclideanNorm x) • x)))) :
    (∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (sphericalConjugatePotential u C c y)) x = 0) ∧
    (∀ x ∈ Ω,
      smoothLaplacian (fun y => -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y)
        x = 0 ∧
      -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) x ∈ euclideanGrade m 2) ∧
    ∀ x ∈ Ω, smoothDirac (fun y => 𝔞 (u y) +
      -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y) x = 0 :=
  sphericalConjugatePotential_conjugateHarmonic hΩ hc hrad hu hΔu hC hC0 h5

/-- **[BDeS04, Corollary 4], p. 11**: with `w = −Γ[h]` and `h` as in Theorem 3, in `Ω`:
(i) `E[u] = −Δ*[h]`; (ii) `Γ[u] = −(E + m − 2)[w]`; (iii) `E[u] = −(Γ − m + 2)[w]`. -/
theorem corollary_4 {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint m → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (u y)) x = 0)
    {C : EuclideanPoint m → ℝ} (hC : ContDiffOn ℝ ∞ C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x)
    (h5 : ∀ x ∈ Ω, smoothLaplaceBeltrami (fun y => 𝔞 (C y)) x =
      𝔞 (-(c ^ (m - 1) * radialDeriv u ((c / euclideanNorm x) • x)))) :
    ∀ x ∈ Ω,
      smoothEuler (fun y => 𝔞 (u y)) x =
          -smoothLaplaceBeltrami (fun y => 𝔞 (sphericalConjugatePotential u C c y)) x ∧
        smoothAngular (fun y => 𝔞 (u y)) x =
          -(smoothEuler (fun y => -smoothAngular
              (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y) x +
            ((m : ℝ) - 2) • -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) x) ∧
        smoothEuler (fun y => 𝔞 (u y)) x =
          -(smoothAngular (fun y => -smoothAngular
              (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y) x -
            ((m : ℝ) - 2) • -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) x) :=
  sphericalConjugatePotential_euler_angular hΩ hc hrad hu hΔu hC hC0 h5

end CliffordAnalysis.BDeS04
