/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CKSmooth.PlaneWaveSeries
public import CliffordAnalysis.GeneralizedPower.SommenRatioNegative
public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegativeInteger
public import CliffordAnalysis.GeneralizedPower.PlaneWaveInteger

/-!
# The comparator challenge: [Som88]

Generated from `CliffordAnalysis/Literature/Sommen1988PlaneWaves.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Complex Set

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Som88

/-! ### §1: basic plane wave decompositions -/

/-- **[Som88, Lemma 1 (i)], p. 103**, `m ≥ 3`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) Pₖ(u⃗) dS_u = ω_{m−1} (∫_{−1}^{1} g(ρt) P_{k,m}(t) (1 − t²)^{(m−3)/2} dt) Pₖ(ξ)`. -/
theorem lemma_1_i {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere n =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin n))) • sphereRestrict n M u) =
      ((sphereMeasure (n - 1)).real univ *
          ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) *
            ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
              (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) •
        sphereRestrict n M (unitSphereNormalize hx) := sorry

/-- **[Som88, Lemma 1 (ii)], p. 103**, `m ≥ 3`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) u⃗ Pₖ(u⃗) dS_u = ω_{m−1} (∫_{−1}^{1} g(ρt) P_{k+1,m}(t) (1 − t²)^{(m−3)/2} dt) ξ Pₖ(ξ)`. -/
theorem lemma_1_ii {n : ℕ} (hn : 3 ≤ n) {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere n =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin n))) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n u) *
            sphereRestrict n M u)) =
      ((sphereMeasure (n - 1)).real univ *
          ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) *
            ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) (k + 1)).eval t /
              (gegenbauerPolynomial (((n : ℝ) - 2) / 2) (k + 1)).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n)
            (euclideanSpaceEquiv n (unitSphereNormalize hx)) *
          sphereRestrict n M (unitSphereNormalize hx)) := sorry

/-- **[Som88, Lemma 1 (i)], p. 103**, `m = 2`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) Pₖ(u⃗) dS_u = 2 (∫_{−1}^{1} g(ρt) T_k(t) (1 − t²)^{−1/2} dt) Pₖ(ξ)`. -/
theorem lemma_1_i_two {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ} {M : CliffordPolynomial 2}
    (hM : M ∈ homogeneousMonogenicSubmodule 2 k) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere 2 =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin 2))) • sphereRestrict 2 M u) =
      (2 * ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) * (Polynomial.Chebyshev.T ℝ k).eval t *
          (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) •
        sphereRestrict 2 M (unitSphereNormalize hx) := sorry

/-- **[Som88, Lemma 1 (ii)], p. 103**, `m = 2`: for `x⃗ = ρξ ≠ 0`,
`∫ g(⟨x⃗, u⃗⟩) u⃗ Pₖ(u⃗) dS_u = 2 (∫_{−1}^{1} g(ρt) T_{k+1}(t) (1 − t²)^{−1/2} dt) ξ Pₖ(ξ)`. -/
theorem lemma_1_ii_two {g : ℝ → ℝ} (hg : Continuous g) {k : ℕ} {M : CliffordPolynomial 2}
    (hM : M ∈ homogeneousMonogenicSubmodule 2 k) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    sphereIntegral (fun u : unitSphere 2 =>
        g (inner ℝ x (u : EuclideanSpace ℝ (Fin 2))) •
          (CliffordAlgebra.ι (euclideanQuadraticForm 2) (euclideanSpaceEquiv 2 u) *
            sphereRestrict 2 M u)) =
      (2 * ∫ t in (-1 : ℝ)..1, g (‖x‖ * t) * (Polynomial.Chebyshev.T ℝ (k + 1)).eval t *
          (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) •
        (CliffordAlgebra.ι (euclideanQuadraticForm 2)
            (euclideanSpaceEquiv 2 (unitSphereNormalize hx)) *
          sphereRestrict 2 M (unitSphereNormalize hx)) := sorry

/-- **[Som88, §1], pp. 103–104**: for `g₁ + i g₂` holomorphic and every `t ∈ R^m`, `t ≠ 0`, the plane
wave `g₁(⟨x⃗, t⟩, x₀|t|) − (t/|t|) g₂(⟨x⃗, t⟩, x₀|t|)` is left monogenic (p. 103) and right
monogenic (p. 104). -/
theorem plane_wave_monogenic {n : ℕ} {t : EuclideanSpace ℝ (Fin n)} (ht : t ≠ 0) {f : ℂ → ℂ}
    {p : ℝ × EuclideanPoint n}
    (hf : DifferentiableAt ℂ f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)) :
    smoothCKDirac (fun q => planeWaveHom (unitSphereNormalize ht)
        (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q))) p = 0 ∧
      smoothCKRightDirac (fun q => planeWaveHom (unitSphereNormalize ht)
        (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q))) p = 0 := sorry

/-- **[Som88, §1], p. 105**: the plane wave generalized power `p^α_θ(t, x)`, for `α ∉ ℤ`, is left and
right monogenic off its cut `arg_θ(t, x) = θ − π`. -/
theorem plane_wave_power_monogenic {n : ℕ} {t : EuclideanSpace ℝ (Fin n)} (ht : t ≠ 0) (α : ℂ)
    (θ : ℝ) {p : ℝ × EuclideanPoint n}
    (hp : Complex.exp (-(θ * I)) * planeWaveArg ht p ∈ slitPlane) :
    smoothCKDirac (planeWavePow ht α θ) p = 0 ∧ smoothCKRightDirac (planeWavePow ht α θ) p = 0 := sorry

/-- **[Som88, §1], p. 105**: for integer `k`, `pᵏ(t, x) = p^k_θ(t, x) = (⟨x⃗, t⟩ − x₀ t)ᵏ`; here
`k ∈ ℕ`. -/
theorem plane_wave_power_natCast {n : ℕ} {t : EuclideanSpace ℝ (Fin n)} (ht : t ≠ 0) (k : ℕ)
    (θ : ℝ) (p : ℝ × EuclideanPoint n) :
    planeWavePow ht k θ p =
      (algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ j, p.2 j * euclideanSpaceEquiv n t j) -
        p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)) ^ k := sorry

/-! ### §2: plane wave decompositions of generalized powers -/

/-- **[Som88, Proposition 2], p. 106**, `𝒞^+`: for `α > −1` and `x⃗ = ρξ`,
`𝒞^+_α(Pₖ)(x⃗) = ω_{m−1}(C_k(α) ρ^α − ξ S_k(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_C_upper {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M)
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • sphereRestrict n M ξ -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ)) := sorry

/-- **[Som88, Proposition 2], p. 106**, `𝒮^+`: for `α > −1` and `x⃗ = ρξ`,
`𝒮^+_α(Pₖ)(x⃗) = ω_{m−1}(C_{k+1}(α) ξ ρ^α + S_{k−1}(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_S_upper {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M))
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ) +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • sphereRestrict n M ξ) := sorry

/-- **[Som88, Proposition 2], p. 106**, `𝒞^−`: for `α > −1` and `x⃗ = ρξ`,
`𝒞^−_α(Pₖ)(x⃗) = ω_{m−1}(C_k(α) ρ^α + ξ S_k(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_C_lower {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M) (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • sphereRestrict n M ξ +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ)) := sorry

/-- **[Som88, Proposition 2], p. 106**, `𝒮^−`: for `α > −1` and `x⃗ = ρξ`,
`𝒮^−_α(Pₖ)(x⃗) = ω_{m−1}(C_{k+1}(α) ξ ρ^α − S_{k−1}(α) ρ^α) Pₖ(ξ)`. -/
theorem proposition_2_S_lower {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (lowerPow α) (sphereMulWeight (sphereRestrictCoord n M))
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ) -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • sphereRestrict n M ξ) := sorry

/-- **[Som88, Theorem 1], p. 107**, on `R^{m+1}_+`: for `α = η − m + 1 − k` and
`m + k − 2 < η < m + k − 1`, that is `−1 < α < 0`,
`Λ^+_{η,k}(x) Pₖ(x⃗) = σ_{m,k}(η + 1)/(ω_{m−1} C_k(α)) ∫ p^α_{π/2}(t, x) Pₖ(t) dS_t`, solved for the
plane-wave integral. -/
theorem theorem_1_upper {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
        generalizedPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} := sorry

/-- **[Som88, Theorem 1], p. 107**, on `R^{m+1}_−`: for `−1 < α < 0`, with `Λ^−_{η,k}` as printed in
Definition 1 (iii), `Λ^−_{η,k}(x) Pₖ(x⃗) = −σ_{m,k}(η + 1)/(ω_{m−1} C_k(α)) ∫ p^α_{−π/2}(t, x) Pₖ(t)
dS_t`, solved for the plane-wave integral; the paper prints no minus sign. -/
theorem theorem_1_lower {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
        generalizedPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} := sorry

/-- **[Som88, §2], p. 108**: the identity obtained with Theorem 1,
`σ_{m,k}(η + 1) S_k(α) = σ_{m,k}(η) C_k(α)`, `η = α + k + m − 1`, for `−1 < α < 0`. -/
theorem sigma_identity {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) := sorry

/-- **[Som88, Theorem 2], p. 108**, first recurrence: `𝒮^±_α(Pₖ) = D 𝒞^±_{α+1}(Pₖ)/(α + 1)`, as
`D 𝒞^±_{α+1} = (α + 1) 𝒮^±_α` on `x₀ ≠ 0`. -/
theorem theorem_2_first {n : ℕ} (α : ℝ) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    smoothCKSpatialDirac (planeWaveIntegral n (fun z => z ^ ((α : ℂ) + 1)) h) p =
      (α + 1) • planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight h) p := sorry

/-- **[Som88, Theorem 2], p. 108**, second recurrence: `𝒞^±_α(Pₖ) = −D 𝒮^±_{α+1}(Pₖ)/(α + 1)`, as
`D 𝒮^±_{α+1} = −(α + 1) 𝒞^±_α` on `x₀ ≠ 0`. -/
theorem theorem_2_second {n : ℕ} (α : ℝ) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    smoothCKSpatialDirac (planeWaveIntegral n (fun z => z ^ ((α : ℂ) + 1)) (sphereMulWeight h)) p =
      -((α + 1) • planeWaveIntegral n (fun z => z ^ (α : ℂ)) h p) := sorry

/-- **[Som88, Corollary 1], p. 108**: `C_{k+1}(α) = (α + 1 − k)/(α + 1) C_k(α + 1)` and
`S_{k−1}(α) = (α + k + m)/(α + 1) S_k(α + 1)`, for `α > −1`. -/
theorem corollary_1_recurrences {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (n + k + α) *
          funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) := sorry

/-- **[Som88, §2], p. 109**: `S_0(α) = −(sin πα/2) B(α/2 + 1, (m − 1)/2)`, for `α > −1`. -/
theorem S_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) :
    funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      -((sphereMeasure (n - 1)).real univ * (Real.sin (Real.pi * α) *
        (Real.Gamma ((α + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((α + n + 1) / 2))))) := sorry

/-- **[Som88, §2], p. 109**: `C_0(α) = ((1 + cos πα)/2) B((α + 1)/2, (m − 1)/2)`, for `α > −1`. -/
theorem C_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ * ((1 + Real.cos (Real.pi * α)) *
        (Real.Gamma ((α + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((α + n) / 2)))) := sorry

/-- **[Som88, §2], p. 109**: the final formula for `C_k(α)`,
`(1 + cos π(α − k))/2^{k+1} · Γ(α + 1) Γ((α − k + 1)/2) Γ((m − 1)/2)/(Γ(α − k + 1) Γ((α + k + m)/2))`,
for `α > k − 1`. -/
theorem C_k_Gamma {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ *
        ((1 + Real.cos (Real.pi * (α - k))) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n) / 2)))) := sorry

/-- **[Som88, §2], p. 109**: the final formula for `S_k(α)`,
`sin π(k − α)/2^{k+1} · Γ(α + 1) Γ((α − k)/2 + 1) Γ((m − 1)/2)/(Γ(α − k + 1) Γ((α + k + m + 1)/2))`,
for `α > k − 1`. -/
theorem S_k_Gamma {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ *
        (Real.sin (Real.pi * (k - α)) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k) / 2 + 1) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n + 1) / 2)))) := sorry

/-- **[Som88, §2], p. 109**: the identity reobtained from the Gamma forms,
`C_k(α)/S_k(α) = σ_{m,k}(η + 1)/σ_{m,k}(η)`, `η = α + k + m − 1`, for `k − 1 < α < k`. -/
theorem ratio_identity {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk : (k : ℝ) - 1 < α)
    (hαk' : α < k) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) := sorry

/-- **[Som88, §2], p. 109**: `C_k(α)` and `S_k(α)` are entire functions: there are entire `C`, `S`
with `ω_{m−1} C(α) = λ_k(Re t^α)` and `ω_{m−1} S(α) = λ_{k+1}(Im t^α)` for real `α > −1`. -/
theorem C_S_entire {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ C S : ℂ → ℂ, Differentiable ℂ C ∧ Differentiable ℂ S ∧
      ∀ α : ℝ, -1 < α →
        ((sphereMeasure (n - 1)).real univ : ℂ) * C α =
            (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) : ℂ) ∧
          ((sphereMeasure (n - 1)).real univ : ℂ) * S α =
            (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) : ℂ) := sorry

/-- **[Som88, §2], p. 110**: `S_k(l) = 0` for `l ∈ ℕ`. -/
theorem S_k_natCast {n : ℕ} (k l : ℕ) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((l : ℝ) : ℂ)).im) = 0 := sorry

/-- **[Som88, §2], p. 110**: `C_k(l) = 0` for `l ∈ ℕ` and `k + l` odd. -/
theorem C_k_natCast_of_odd {n : ℕ} (hn : 2 ≤ n) {k l : ℕ} (h : Odd (k + l)) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((l : ℝ) : ℂ)).re) = 0 := sorry

/-- **[Som88, §2], p. 110**: `C_k(l) = 0` for `l ∈ ℕ` and `l < k`, by the orthogonality of the
`P_{k,m}`; the paper adds `k + l` even, the odd case being the previous remark. -/
theorem C_k_natCast_of_lt {n : ℕ} {k l : ℕ} (h : l < k) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((l : ℝ) : ℂ)).re) = 0 := sorry

/-- **[Som88, Proposition 4], p. 110**, for `l = k + 2s > 0`, in the library's form: on all of
`R^{m+1}`, `𝒞^±_l(Pₖ) = ∫ (⟨x⃗, t⟩ − x₀t)^{k+2s} Pₖ(t) dS_t = ω_{m−1} C_k(k + 2s) p_{k+2s,k,m}(x) Pₖ(ξ)`
with `ω_{m−1} C_k(k + 2s) = λ_k(t^{k+2s})` and `p_{k+2s,k,m}(x) Pₖ(ξ) = (−1)ˢ CK(x^{2s} Pₖ)`. -/
theorem proposition_4_C {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) (hks : 0 < k + 2 * s) :
    planeWaveIntegral n (fun z => z ^ (k + 2 * s)) (sphereRestrictCoord n M) = fun p =>
      ((-1 : ℝ) ^ s * funkHeckeCoefficient n k (fun t => t ^ (k + 2 * s))) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * s) M)) p := sorry

/-- **[Som88, Proposition 4], p. 110**, for `l = k + 2s + 1`, in the library's form: on all of
`R^{m+1}`, `𝒮^±_l(Pₖ) = ∫ (⟨x⃗, t⟩ − x₀t)^{k+2s+1} t Pₖ(t) dS_t
= ω_{m−1} C_{k+1}(k + 2s + 1) q_{k+2s+1,k,m}(x) Pₖ(ξ)` with
`ω_{m−1} C_{k+1}(k + 2s + 1) = λ_{k+1}(t^{k+2s+1})` and
`q_{k+2s+1,k,m}(x) Pₖ(ξ) = (−1)ˢ CK(x^{2s+1} Pₖ)`. -/
theorem proposition_4_S {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) :
    planeWaveIntegral n (fun z => z ^ (k + 2 * s + 1)) (sphereMulWeight (sphereRestrictCoord n M)) =
      fun p => ((-1 : ℝ) ^ s * funkHeckeCoefficient n (k + 1) (fun t => t ^ (k + 2 * s + 1))) •
        ckRealize n (ckExtension (polynomialPositionPower (2 * s + 1) M)) p := sorry

/-- **[Som88, Proposition 4], p. 110**, the vanishing: `𝒞^±_l(Pₖ) = 0` for every `l ∈ ℕ` not of the
form `k + 2s`, on all of `R^{m+1}`. -/
theorem proposition_4_C_eq_zero {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {l : ℕ} (hl : ∀ s : ℕ, l ≠ k + 2 * s) :
    planeWaveIntegral n (fun z => z ^ l) (sphereRestrictCoord n M) = 0 := sorry

/-- **[Som88, Proposition 4], p. 110**, the vanishing: `𝒮^±_l(Pₖ) = 0` for every `l ∈ ℕ` not of the
form `k + 2s + 1`, on all of `R^{m+1}`. -/
theorem proposition_4_S_eq_zero {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {l : ℕ} (hl : ∀ s : ℕ, l ≠ k + 2 * s + 1) :
    planeWaveIntegral n (fun z => z ^ l) (sphereMulWeight (sphereRestrictCoord n M)) = 0 := sorry

/-- **[Som88, Lemma 2 (i)], p. 110**: for `k + l` odd, `S_k(−l) = 0` and `C_k(−l) = 0`. -/
theorem lemma_2_i (n k l : ℕ) (h : Odd (k + l)) :
    planeWaveConstIm n (k + 1) (-(l : ℝ)) = 0 ∧ planeWaveConstRe n k (-(l : ℝ)) = 0 := sorry

/-- **[Som88, Lemma 2 (ii)], p. 110**: for `m` odd and `l > m + k`, `S_k(−l) = 0`. -/
theorem lemma_2_ii {n : ℕ} (k l : ℕ) (hn : Odd n) (hl : n + k < l) :
    planeWaveConstIm n (k + 1) (-(l : ℝ)) = 0 := sorry

/-- **[Som88, Lemma 2 (iii)], p. 110**: for `m` even and `l ≥ m + k`, `C_k(−l) = 0`. -/
theorem lemma_2_iii {n : ℕ} (k l : ℕ) (hn : Even n) (hl : n + k ≤ l) :
    planeWaveConstRe n k (-(l : ℝ)) = 0 := sorry

/-- **[Som88, Theorem 3 (i)], p. 111**, first formula: for `l = k + m + 2s`,
`𝒞^±_{−l}(Pₖ) = ∓ω_{m−1} S_k(−l) q_{−l,k,m} Pₖ(ξ)`. -/
theorem theorem_3_i_C {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereRestrictCoord n M))
        (fun p => (-((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) (-l))) •
          planeWaveOuterNeg n s M p) {p | 0 < p.1} ∧
      EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereRestrictCoord n M))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n (k + 1) (-l)) •
          planeWaveOuterNeg n s M p) {p | p.1 < 0} := sorry

/-- **[Som88, Theorem 3 (i)], p. 111**, second formula: for `l = k + m + 2s`,
`𝒮^±_{−l−1}(Pₖ) = ±ω_{m−1} S_{k−1}(−l − 1) p_{−l−1,k,m} Pₖ(ξ)`; the paper prints no sign. -/
theorem theorem_3_i_S {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s M p) {p | 0 < p.1} ∧
      EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => (-((sphereMeasure (n - 1)).real univ * planeWaveConstIm n k (-(l + 1 : ℕ)))) •
          planeWaveInnerNeg n s M p) {p | p.1 < 0} := sorry

/-- **[Som88, Theorem 3 (ii)], p. 111**, first formula: for `l = k + m + 2s`,
`𝒮^±_{−l}(Pₖ) = ω_{m−1} C_{k+1}(−l) q_{−l,k,m} Pₖ(ξ)`. -/
theorem theorem_3_ii_S {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-(l : ℤ))) (sphereMulWeight (sphereRestrictCoord n M)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n (k + 1) (-l)) •
          planeWaveOuterNeg n s M p) {p | p.1 ≠ 0} := sorry

/-- **[Som88, Theorem 3 (ii)], p. 111**, second formula: for `l = k + m + 2s`,
`𝒞^±_{−l−1}(Pₖ) = ω_{m−1} C_k(−l − 1) p_{−l−1,k,m} Pₖ(ξ)`. -/
theorem theorem_3_ii_C {n k : ℕ} {M : CliffordPolynomial n} (hn : 2 ≤ n)
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) {l : ℕ} (hl : l = k + n + 2 * s) :
    EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ))) (sphereRestrictCoord n M))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstRe n k (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s M p) {p | p.1 ≠ 0} := sorry

/-- **[Som88, Corollary 1 (i)], p. 111**: for `m` even, in `R^{m+1}_±`,
`(1/ω_{m+1}) (x₀ − x⃗)/|x₀ − x⃗|^{m+1} = ±((−1)^{m/2} (m − 1)!/(2(2π)^m)) ∫ (⟨x⃗, t⟩ − x₀ t)^{−m} dS_t`,
the plane wave decomposition of the fundamental solution of `∂/∂x₀ + D`. -/
theorem corollary_1_i {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0) :
    (1 / (sphereMeasure (n + 1)).real univ) • ckCauchyKernel n p =
      ((SignType.sign p.1 : ℝ) * (-1) ^ (n / 2) *
          ((n - 1).factorial / (2 * (2 * Real.pi) ^ n))) •
        planeWaveIntegral n (fun z => z ^ (-(n : ℤ)))
          (ContinuousMap.const _ (euclideanCliffordCoordinateEquiv n 1)) p := sorry

/-- **[Som88, Corollary 1 (ii)], p. 111**: for `m` odd,
`(1/ω_{m+1}) (x₀ − x⃗)/|x₀ − x⃗|^{m+1} = ((−1)^{(m+1)/2} (m − 1)!/(2(2π)^m)) ∫ (⟨x⃗, t⟩ − x₀ t)^{−m} t
dS_t`, here off `x₀ = 0`. -/
theorem corollary_1_ii {n : ℕ} (hn : Odd n) {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    (1 / (sphereMeasure (n + 1)).real univ) • ckCauchyKernel n p =
      ((-1) ^ ((n + 1) / 2) * ((n - 1).factorial / (2 * (2 * Real.pi) ^ n))) •
        planeWaveIntegral n (fun z => z ^ (-(n : ℤ)))
          (sphereMulWeight (ContinuousMap.const _ (euclideanCliffordCoordinateEquiv n 1))) p := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[Som88, Definition 1 (iii), p. 106; Theorem 1, p. 107]**, as printed: on `R^{m+1}_−`, with
`Λ^−_{η,k}` as printed, `Λ^−_{η,k}(x) Pₖ(x⃗) = σ_{m,k}(η + 1)/(ω_{m−1} C_k(α)) ∫ p^α_{−π/2}(t, x)
Pₖ(t) dS_t`, solved for the plane-wave integral, fails for `−1 < α < 0`, `k = 0`, `P₀ = 1`. -/
theorem theorem_1_lower_printed {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (hα0 : α < 0) :
    ¬ EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n 1))
      (fun p => (funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + n) (((n : ℝ) + 1) / 2)) •
        generalizedPowerIntegralNeg (α + n - 1) 0 1 p)
      {p | p.1 < 0} := sorry

/-- **[Som88, Theorem 3 (i)], p. 111**, as printed: for `m` even and `l = k + m + 2s`,
`𝒮^±_{−l−1}(Pₖ) = ω_{m−1} S_{k−1}(−l − 1) p_{−l−1,k,m} Pₖ(ξ)` on both half spaces fails on
`R^{m+1}_−` for `k = 0`, `P₀ = 1`. -/
theorem theorem_3_i_S_printed {n : ℕ} (hn : 2 ≤ n) (he : Even n) (s : ℕ) {l : ℕ}
    (hl : l = n + 2 * s) :
    ¬ EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n 1)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n 0 (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s 1 p) {p | p.1 < 0} := sorry

end CliffordAnalysis.Comparator.Som88
