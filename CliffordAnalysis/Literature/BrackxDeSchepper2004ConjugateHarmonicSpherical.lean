/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphericalConjugateExamples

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
* in Examples 1, 2 and 4 the limit cases `c = 0` and `c = +∞` of the construction (the library's
  Theorem 3 takes `0 < c`) are computed directly: in Examples 1 and 4 `h` is
  `sphericalConjugatePotential` with `c = 0` (in Example 4 `m ≥ 3`, `0 < |x| < 1`), in Example 2
  the integral from `+∞` is `−∫_r^∞`; the paper's `x₁`, `e₁`, `x₂`, `e₂` are `xᵢ`, `eᵢ`, `xⱼ`, `eⱼ`
  for any `i ≠ j`, and `e_r = ω = x/r`; in Example 1 `w` and `w̃` enter the identities of `E` and
  `Γ` through their computed forms `(x eᵢ + xᵢ)/(m − 1)` and `xⱼeⱼeᵢ`; in Example 4 `P` is taken
  without `1/a_m`, `Q` is `ballConjPoisson` ([BVA93]'s `Q_m`), `F` is `conjPoissonPrimitive`, and
  the integral of the `ℝ_{0,m}`-valued `ρ^{m−3}Γ[P(ρω, η)]` is taken in the coordinates `𝔈`;
* three printed forms are refuted: in Example 1 the tangential conjugate drops the factors `ω₁` of
  `ω₁ω₂e₂, …, ω₁ωₘeₘ` (`example_1_v_printed`); in Example 2 `w = Γ[h]` is printed for `−Γ[h]`,
  the rest of the line being right (`example_2_printed`); in Example 4 `∂_rF` is printed
  `r^{m/2}/(…)^{m/2}` for `r^{m−2}/(…)^{m/2}` (`example_4_printed`, the printed primitive of
  [BDKDE05b] in the same dimension);
* not stated: Theorem 2, which recalls [BDS02, Theorem 1]
  (`Literature/BrackxEtAl2002ConjugateHarmonic.lean`), Definitions 3–4, and §7 (the complex plane
  revisited).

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
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝐞" k:max => CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector k)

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

/-- **[BDeS04, Example 1], p. 12**: for `u = x₁ = rω₁` (here `xᵢ`, `eᵢ` for the paper's `x₁`,
`e₁`), with `c = 0` and `C = 0`, `h = r^{2−m}∫₀ʳ ρ^{m−3}ρω₁ dρ = x₁/(m − 1)` and
`w = −Γ[h] = (r/(m − 1))(ωe₁ + ω₁) = (x e₁ + x₁)/(m − 1)`. -/
theorem example_1 (hm : 2 ≤ m) (i : Fin m) (x : EuclideanPoint m) :
    sphericalConjugatePotential (fun y => y i) (fun _ => 0) 0 x = x i / ((m : ℝ) - 1) ∧
      -smoothAngular (fun y => 𝔞 (sphericalConjugatePotential (fun y => y i) (fun _ => 0) 0 y)) x =
        ((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) :=
  ⟨sphericalConjugatePotential_coord i hm x,
    neg_smoothAngular_sphericalConjugatePotential_coord i hm x⟩

/-- **[BDeS04, Example 1], p. 12**, corrected: the tangential conjugate
`v = −e_r w = (r/(m − 1))[(1 − ω₁²)e₁ − ω₁ω₂e₂ − … − ω₁ωₘeₘ]`, `x ≠ 0`; the paper prints the
factors `ω₁` of the last terms dropped (`example_1_v_printed`). -/
theorem example_1_v (i : Fin m) {x : EuclideanPoint m} (hx : x ≠ 0) :
    -(ιₘ ((euclideanNorm x)⁻¹ • x) * (((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)))) =
      (euclideanNorm x / ((m : ℝ) - 1)) • ((1 - (x i / euclideanNorm x) ^ 2) • 𝐞 i -
        ∑ k ∈ Finset.univ.erase i, (x i / euclideanNorm x * (x k / euclideanNorm x)) • 𝐞 k) :=
  neg_mul_example1W i x hx

/-- **[BDeS04, Example 1], p. 12**, as printed: `v = (r/(m − 1))[(1 − ω₁²)e₁ − ω₂e₂ − … − ωₘeₘ]`
fails at `x = e₂`. -/
theorem example_1_v_printed (hm : 2 ≤ m) (i : Fin m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 →
      -(ιₘ ((euclideanNorm x)⁻¹ • x) * (((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)))) =
        (euclideanNorm x / ((m : ℝ) - 1)) • ((1 - (x i / euclideanNorm x) ^ 2) • 𝐞 i -
          ∑ k ∈ Finset.univ.erase i, (x k / euclideanNorm x) • 𝐞 k) :=
  not_forall_neg_mul_example1W_printed i hm

/-- **[BDeS04, Example 1], pp. 12–13**: `f = u + w = x₁ + (1/(m − 1))(x₂e₂ + … + xₘeₘ)e₁` is
monogenic, and, by direct calculation, `E[u] = u`, `Γ[u] = −x e₁ − x₁`, `E[w] = w`,
`Γ[w] = −x₁ + ((m − 2)/(m − 1))(x₂e₂ + … + xₘeₘ)e₁`. -/
theorem example_1_f (hm : 2 ≤ m) (i : Fin m) (x : EuclideanPoint m) :
    𝔞 (x i) + ((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) =
        𝔞 (x i) + ((m : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.erase i, x k • (𝐞 k * 𝐞 i) ∧
      smoothDirac (fun y => 𝔞 (y i) + ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i))) x = 0 ∧
      smoothEuler (fun y => 𝔞 (y i)) x = 𝔞 (x i) ∧
      smoothAngular (fun y => 𝔞 (y i)) x = -(ιₘ x * 𝐞 i) - 𝔞 (x i) ∧
      smoothEuler (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i))) x =
        ((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) ∧
      smoothAngular (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i))) x =
        -𝔞 (x i) + (((m : ℝ) - 2) / ((m : ℝ) - 1)) •
          ∑ k ∈ Finset.univ.erase i, x k • (𝐞 k * 𝐞 i) :=
  ⟨by rw [← example1W_apply, example1W_eq_sum], smoothDirac_coord_add_example1W i hm x,
    smoothEuler_coord i x, smoothAngular_coord i x, smoothEuler_example1W i x,
    smoothAngular_example1W_eq_sum i hm x⟩

/-- **[BDeS04, Example 1], p. 13**: `g = x₁ + x₂e₂e₁ = u + w̃` (here `xᵢ + xⱼeⱼeᵢ`, `j ≠ i`) is
monogenic, with `E[w̃] = w̃` and `Γ[w̃] = −x₁ + (x₃e₃ + … + xₘeₘ)e₁`. -/
theorem example_1_g (i j : Fin m) (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothDirac (fun y => 𝔞 (y i) + y j • (𝐞 j * 𝐞 i)) x = 0 ∧
      smoothEuler (fun y => y j • (𝐞 j * 𝐞 i)) x = x j • (𝐞 j * 𝐞 i) ∧
      smoothAngular (fun y => y j • (𝐞 j * 𝐞 i)) x =
        -𝔞 (x i) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) :=
  ⟨smoothDirac_coord_add_example1Wt i j x, smoothEuler_example1Wt i j x,
    smoothAngular_example1Wt i j hij x⟩

/-- **[BDeS04, Example 1], p. 13**: `E[u] + (Γ − m + 2)[w̃] = [−(m − 2)x₂e₂ + x₃e₃ + … + xₘeₘ]e₁
= (E + m − 2)[w − w̃]` and `Γ[u] + (E + m − 2)[w̃] = [(m − 2)x₂e₂ − x₃e₃ − … − xₘeₘ]e₁
= −(E + m − 2)[w − w̃]`, in agreement with (8) and (9). -/
theorem example_1_eight_nine (hm : 2 ≤ m) (i j : Fin m) (hij : j ≠ i) (x : EuclideanPoint m) :
    (smoothEuler (fun y => 𝔞 (y i)) x +
        (smoothAngular (fun y => y j • (𝐞 j * 𝐞 i)) x - ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i))) =
      -((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) ∧
    -((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) =
      smoothEuler (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x +
        ((m : ℝ) - 2) • (((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) - x j • (𝐞 j * 𝐞 i))) ∧
    (smoothAngular (fun y => 𝔞 (y i)) x +
        (smoothEuler (fun y => y j • (𝐞 j * 𝐞 i)) x + ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i))) =
      ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) - ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) ∧
    ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) - ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) =
      -(smoothEuler (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x +
        ((m : ℝ) - 2) • (((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) - x j • (𝐞 j * 𝐞 i)))) :=
  ⟨example1_eight i j hm hij x, example1_nine i j hm hij x⟩

/-- **[BDeS04, Example 1], p. 13**: `Γ[w − w̃] = ((m − 2)/(m − 1))x₂e₂e₁
− (1/(m − 1))(x₃e₃ + … + xₘeₘ)e₁ = −E[w − w̃]`. -/
theorem example_1_gamma (hm : 2 ≤ m) (i j : Fin m) (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothAngular (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x =
      (((m : ℝ) - 2) / ((m : ℝ) - 1)) • (x j • (𝐞 j * 𝐞 i)) -
        (1 / ((m : ℝ) - 1)) • ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) ∧
    smoothAngular (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x =
      -smoothEuler (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x :=
  example1_gamma_sub i j hm hij x

/-- **[BDeS04, Example 2], p. 13**: for `u₁ = x₁/rᵐ = ω₁/r^{m−1}`, harmonic in `ℝᵐ ∖ {0}`, with
the limit case `c = +∞` and `C = 0`, `h = r^{2−m}∫_{+∞}^r ρ^{m−3}ω₁/ρ^{m−1} dρ = −ω₁/r^{m−1}`, and
`w = −Γ[h] = −(1/r^{m−1})(ωe₁ + ω₁) = −(x e₁ + x₁)/rᵐ`; the paper prints `w = Γ[h]`
(`example_2_printed`). -/
theorem example_2 (i : Fin m) {x : EuclideanPoint m} (hx : x ≠ 0) :
    euclideanNorm x ^ (2 - (m : ℤ)) * -∫ ρ in Set.Ioi (euclideanNorm x), ρ ^ ((m : ℤ) - 3) *
      (((ρ / euclideanNorm x) • x) i / euclideanNorm ((ρ / euclideanNorm x) • x) ^ m) =
      -(x i / euclideanNorm x ^ m) ∧
    -smoothAngular (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) x =
      -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) :=
  ⟨example2_potential i hx, neg_smoothAngular_neg_coord_div i hx⟩

/-- **[BDeS04, Example 2], p. 13**, as printed: "`w = Γ[h] = −ω∂_ω[ω₁/r^{m−1}] =
−(1/r^{m−1})(ωe₁ + ω₁)`"; `Γ[h]` is the opposite, the first equality fails at `x = e₂`. -/
theorem example_2_printed (hm : 2 ≤ m) (i : Fin m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 →
      smoothAngular (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) x =
        -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) :=
  not_forall_smoothAngular_neg_coord_div_printed i hm

/-- **[BDeS04, Example 2], p. 13**: the tangential conjugate
`v = −e_r w = (1/r^{m−1})[(ω₁² − 1)e₁ + ω₁ω₂e₂ + … + ω₁ωₘeₘ]` and the monogenic
`f = u + w = −(1/r^{m−1})(ω₁e₁ + … + ωₘeₘ)e₁ = (x̄/rᵐ)e₁`, in `ℝᵐ ∖ {0}`. -/
theorem example_2_f (i : Fin m) {x : EuclideanPoint m} (hx : x ≠ 0) :
    -(ιₘ ((euclideanNorm x)⁻¹ • x) * (-(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)))) =
        (euclideanNorm x ^ (m - 1))⁻¹ • (((x i / euclideanNorm x) ^ 2 - 1) • 𝐞 i +
          ∑ k ∈ Finset.univ.erase i, (x i / euclideanNorm x * (x k / euclideanNorm x)) • 𝐞 k) ∧
      𝔞 (x i / euclideanNorm x ^ m) + -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) =
        -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i) ∧
      smoothDirac (fun y => 𝔞 (y i / euclideanNorm y ^ m) +
        -(euclideanNorm y ^ m)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i))) x = 0 :=
  ⟨example2_tangential i hx, example2_f i x, smoothDirac_example2 i hx⟩

/-- **[BDeS04, Example 4], p. 15**: for the Poisson kernel
`P(x, η) = (1/a_m)(1 − |x|²)/|x − η|ᵐ` (here without `1/a_m`) with `c = 0` and `C = 0`,
`h(rω) = r^{2−m}∫₀ʳ ρ^{m−3}P(ρω, η) dρ` gives the angular conjugate
`Q(rω, η) = −Γ[h] = −(1/r^{m−2})∫₀ʳ ρ^{m−3}Γ[P(ρω, η)] dρ` in `B(0, 1)`, which is [BVA93]'s
`Q(x, η) = (2/|x − η|ᵐ − ((m − 2)/|x|^{m−1})F(r, ⟨ω, η⟩)) x ∧ η`, `F(0, t) = 0`,
`∂_rF = r^{m−2}/(1 − 2rt + r²)^{m/2}`; `0 < |x| < 1`, `m ≥ 3`. The paper prints
`∂_rF = r^{m/2}/(…)^{m/2}` (`example_4_printed`). -/
theorem example_4 (hm : 3 ≤ m) {η : EuclideanPoint m} (hη : euclideanNormSq η = 1)
    {x : EuclideanPoint m} (hx0 : x ≠ 0) (hx : euclideanNormSq x < 1) :
    -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential
      (fun z => (1 - euclideanNormSq z) / euclideanNorm (z - η) ^ m) (fun _ => 0) 0 z)) x =
        ballConjPoisson x η ∧
    𝔈 (ballConjPoisson x η) = -(euclideanNorm x ^ (2 - (m : ℤ))) • ∫ ρ in (0 : ℝ)..euclideanNorm x,
      ρ ^ ((m : ℤ) - 3) • 𝔈 (smoothAngular
        (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - η) ^ m))
        ((ρ / euclideanNorm x) • x)) ∧
    ballConjPoisson x η =
      (2 / euclideanNorm (η - x) ^ m - ((m : ℝ) - 2) / euclideanNorm x ^ (m - 1) *
        conjPoissonPrimitive m (euclideanNorm x) ((∑ i, x i * η i) / euclideanNorm x)) •
      cliffordOuter (ιₘ x) (ιₘ η) :=
  ⟨neg_smoothAngular_sphericalConjugatePotential_poisson hm hη hx0 hx,
    ballConjPoisson_eq_integral_smoothAngular hm hη hx0 hx,
    ballConjPoisson_eq (by omega) hx0 hx hη⟩

/-- **[BDeS04, Example 4], p. 15**, as printed: with `F(0, t) = 0` and
`∂_rF = r^{m/2}/(1 − 2rt + r²)^{m/2}`, the closed form is not `Q`. -/
theorem example_4_printed :
    ¬ ∀ n : ℕ, 2 ≤ n → ∀ x y : EuclideanPoint n, x ≠ 0 → euclideanNormSq x < 1 →
      euclideanNormSq y = 1 →
      ballConjPoisson x y =
        (2 / euclideanNorm (y - x) ^ n - ((n : ℝ) - 2) / euclideanNorm x ^ (n - 1) *
          conjPoissonPrimitivePrinted n (euclideanNorm x)
            ((∑ i, x i * y i) / euclideanNorm x)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) x)
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y) :=
  not_ballConjPoisson_printed

end CliffordAnalysis.BDeS04
