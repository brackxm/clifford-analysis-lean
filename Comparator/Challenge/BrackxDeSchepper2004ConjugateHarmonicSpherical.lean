/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.SphericalConjugateExamples

/-!
# The comparator challenge: [BDeS04]

Generated from `CliffordAnalysis/Literature/BrackxDeSchepper2004ConjugateHarmonicSpherical.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeS04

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
        smoothAngular (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x := sorry

/-- **[BDeS04, Lemma 1], p. 6**, the other order: `r² Δ = (m − 2 + E − Γ)(E + Γ)`. -/
theorem lemma_1_symm {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      ((m : ℝ) - 2) • (smoothEuler f x + smoothAngular f x) +
        smoothEuler (fun y => smoothEuler f y + smoothAngular f y) x -
        smoothAngular (fun y => smoothEuler f y + smoothAngular f y) x := sorry

/-- **[BDeS04, §3], p. 5**: `E` and `Γ` are commuting operators. -/
theorem section_3_commute {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    smoothEuler (smoothAngular f) x = smoothAngular (smoothEuler f) x := sorry

/-- **[BDeS04, §3], p. 6**: `∂ₓ E − E ∂ₓ = ∂ₓ`. -/
theorem section_3_dirac_euler {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    smoothEuler (smoothDirac f) x = smoothDirac (smoothEuler f) x - smoothDirac f x := sorry

/-- **[BDeS04, Example 3], p. 14**: for `u = r^k Y_k(ω)` harmonic and homogeneous of degree
`k`, `f = u − Γ[u]/(m + k − 2) = (1/(m + k − 2))(m + k − 2 − Γ)[u]` is monogenic, an inner
spherical monogenic of degree `k`. -/
theorem example_3 {u : EuclideanPoint m → EuclideanCliffordAlgebra m} (hu : CliffordSmooth u)
    (hΔ : ∀ x, smoothLaplacian u x = 0) {k : ℝ}
    (hhom : ∀ x, ∀ t : ℝ, 0 < t → u (t • x) = t ^ k • u x) (hk : (m : ℝ) + k - 2 ≠ 0)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => u y - ((m : ℝ) + k - 2)⁻¹ • smoothAngular u y) x = 0 := sorry

/-- **[BDeS04, Example 3], p. 15**: for `u = Y_k(ω)/r^{m+k−2}` harmonic in `ℝᵐ ∖ {0}` and
homogeneous of degree `−(m + k − 2)`, `f = u + Γ[u]/k` is monogenic there, an outer spherical
monogenic. -/
theorem example_3_outer {u : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hu : CliffordSmoothOn u {x | x ≠ 0}) (hΔ : ∀ x, x ≠ 0 → smoothLaplacian u x = 0) {k : ℝ}
    (hk : k ≠ 0)
    (hhom : ∀ x, x ≠ 0 → ∀ t : ℝ, 0 < t → u (t • x) = t ^ (-((m : ℝ) + k - 2)) • u x)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => u y + k⁻¹ • smoothAngular u y) x = 0 := sorry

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
      -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y) x = 0 := sorry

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
            ((m : ℝ) - 2) • -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) x) := sorry

/-- **[BDeS04, Example 1], p. 12**: for `u = x₁ = rω₁` (here `xᵢ`, `eᵢ` for the paper's `x₁`,
`e₁`), with `c = 0` and `C = 0`, `h = r^{2−m}∫₀ʳ ρ^{m−3}ρω₁ dρ = x₁/(m − 1)` and
`w = −Γ[h] = (r/(m − 1))(ωe₁ + ω₁) = (x e₁ + x₁)/(m − 1)`. -/
theorem example_1 (hm : 2 ≤ m) (i : Fin m) (x : EuclideanPoint m) :
    sphericalConjugatePotential (fun y => y i) (fun _ => 0) 0 x = x i / ((m : ℝ) - 1) ∧
      -smoothAngular (fun y => 𝔞 (sphericalConjugatePotential (fun y => y i) (fun _ => 0) 0 y)) x =
        ((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) := sorry

/-- **[BDeS04, Example 1], p. 12**, corrected: the tangential conjugate
`v = −e_r w = (r/(m − 1))[(1 − ω₁²)e₁ − ω₁ω₂e₂ − … − ω₁ωₘeₘ]`, `x ≠ 0`; the paper prints the
factors `ω₁` of the last terms dropped (`example_1_v_printed`). -/
theorem example_1_v (i : Fin m) {x : EuclideanPoint m} (hx : x ≠ 0) :
    -(ιₘ ((euclideanNorm x)⁻¹ • x) * (((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)))) =
      (euclideanNorm x / ((m : ℝ) - 1)) • ((1 - (x i / euclideanNorm x) ^ 2) • 𝐞 i -
        ∑ k ∈ Finset.univ.erase i, (x i / euclideanNorm x * (x k / euclideanNorm x)) • 𝐞 k) := sorry

/-- **[BDeS04, Example 1], p. 12**, as printed: `v = (r/(m − 1))[(1 − ω₁²)e₁ − ω₂e₂ − … − ωₘeₘ]`
fails at `x = e₂`. -/
theorem example_1_v_printed (hm : 2 ≤ m) (i : Fin m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 →
      -(ιₘ ((euclideanNorm x)⁻¹ • x) * (((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)))) =
        (euclideanNorm x / ((m : ℝ) - 1)) • ((1 - (x i / euclideanNorm x) ^ 2) • 𝐞 i -
          ∑ k ∈ Finset.univ.erase i, (x k / euclideanNorm x) • 𝐞 k) := sorry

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
          ∑ k ∈ Finset.univ.erase i, x k • (𝐞 k * 𝐞 i) := sorry

/-- **[BDeS04, Example 1], p. 13**: `g = x₁ + x₂e₂e₁ = u + w̃` (here `xᵢ + xⱼeⱼeᵢ`, `j ≠ i`) is
monogenic, with `E[w̃] = w̃` and `Γ[w̃] = −x₁ + (x₃e₃ + … + xₘeₘ)e₁`. -/
theorem example_1_g (i j : Fin m) (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothDirac (fun y => 𝔞 (y i) + y j • (𝐞 j * 𝐞 i)) x = 0 ∧
      smoothEuler (fun y => y j • (𝐞 j * 𝐞 i)) x = x j • (𝐞 j * 𝐞 i) ∧
      smoothAngular (fun y => y j • (𝐞 j * 𝐞 i)) x =
        -𝔞 (x i) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) := sorry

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
        ((m : ℝ) - 2) • (((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) - x j • (𝐞 j * 𝐞 i)))) := sorry

/-- **[BDeS04, Example 1], p. 13**: `Γ[w − w̃] = ((m − 2)/(m − 1))x₂e₂e₁
− (1/(m − 1))(x₃e₃ + … + xₘeₘ)e₁ = −E[w − w̃]`. -/
theorem example_1_gamma (hm : 2 ≤ m) (i j : Fin m) (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothAngular (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x =
      (((m : ℝ) - 2) / ((m : ℝ) - 1)) • (x j • (𝐞 j * 𝐞 i)) -
        (1 / ((m : ℝ) - 1)) • ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) ∧
    smoothAngular (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x =
      -smoothEuler (fun y => ((m : ℝ) - 1)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i)) - y j • (𝐞 j * 𝐞 i)) x := sorry

/-- **[BDeS04, Example 2], p. 13**: for `u₁ = x₁/rᵐ = ω₁/r^{m−1}`, harmonic in `ℝᵐ ∖ {0}`, with
the limit case `c = +∞` and `C = 0`, `h = r^{2−m}∫_{+∞}^r ρ^{m−3}ω₁/ρ^{m−1} dρ = −ω₁/r^{m−1}`, and
`w = −Γ[h] = −(1/r^{m−1})(ωe₁ + ω₁) = −(x e₁ + x₁)/rᵐ`; the paper prints `w = Γ[h]`
(`example_2_printed`). -/
theorem example_2 (i : Fin m) {x : EuclideanPoint m} (hx : x ≠ 0) :
    euclideanNorm x ^ (2 - (m : ℤ)) * -∫ ρ in Set.Ioi (euclideanNorm x), ρ ^ ((m : ℤ) - 3) *
      (((ρ / euclideanNorm x) • x) i / euclideanNorm ((ρ / euclideanNorm x) • x) ^ m) =
      -(x i / euclideanNorm x ^ m) ∧
    -smoothAngular (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) x =
      -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) := sorry

/-- **[BDeS04, Example 2], p. 13**, as printed: "`w = Γ[h] = −ω∂_ω[ω₁/r^{m−1}] =
−(1/r^{m−1})(ωe₁ + ω₁)`"; `Γ[h]` is the opposite, the first equality fails at `x = e₂`. -/
theorem example_2_printed (hm : 2 ≤ m) (i : Fin m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 →
      smoothAngular (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) x =
        -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) := sorry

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
        -(euclideanNorm y ^ m)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i))) x = 0 := sorry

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
      cliffordOuter (ιₘ x) (ιₘ η) := sorry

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
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y) := sorry

end CliffordAnalysis.Comparator.BDeS04
