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
# The comparator challenge: [Bra19]

Generated from `CliffordAnalysis/Literature/Brackx2019RadialAngularDerivatives.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.Bra19

/-! ### §1: the spherical mean -/

/-- **[Bra19, (2)], p. 2**: `φ(0) = ⟨δ(x), φ(x)⟩ = ⟨δ(r), Σ⁰[φ](r)⟩ = Σ⁰[φ](0)`, with the spherical
mean `Σ⁰[φ](r) = (1/a_m) ∫_{S^{m−1}} φ(rω) dS_ω`. -/
theorem equation_2 {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    deltaLinear m φ = ((sphereMeasure m).real Set.univ)⁻¹ * sphereIntegralRadial m φ 0 := sorry

/-- **[Bra19, §1], p. 2**: the spherical mean `Σ⁰[φ](r)` is an even function of `r`, whence its
odd order derivatives vanish at the origin: `{∂_r^{2ℓ+1}Σ⁰[φ](r)}|_{r=0} = 0`. -/
theorem section_1_odd_derivatives {m : ℕ} (φ : 𝓓(euclideanOpens m, ℝ)) (l : ℕ) :
    iteratedDeriv (2 * l + 1)
      (fun r => ((sphereMeasure m).real Set.univ)⁻¹ * sphereIntegralRadial m φ r) 0 = 0 := sorry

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
      ∀ (r : ℝ) (w : EuclideanPoint m), euclideanNorm w = 1 → φ (r • w) = ψ (r, w) := sorry

/-! ### §3: signumdistributions -/

/-- **[Bra19, §3], pp. 4–5**: by definition there is a one-to-one correspondence between the
spaces `D(ℝ^m)` and `Ω(ℝ^m; ℝ^m)`: `φ ↦ ωφ` is one-to-one on test functions. -/
theorem section_3_correspondence {m : ℕ} (hm : 0 < m) : Function.Injective (signumLinear m) := sorry

/-- **[Bra19, (6)], p. 5**: the signumdistribution `T^∨` associated to the distribution `T`
satisfies `⟨T^∨, ωφ⟩ = −⟨T, φ⟩` for all test functions `φ ∈ D(ℝ^m)`. -/
theorem equation_6 {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : toSignum hm T (signumEquiv hm φ) = -T φ := sorry

/-- **[Bra19, (7)], p. 5**: the distribution `ˢS^∧` associated to the signumdistribution `ˢS`
satisfies `⟨ˢS, ωφ⟩ = −⟨ˢS^∧, φ⟩`. -/
theorem equation_7 {m : ℕ} (hm : 0 < m) (S : SignumDistribution m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : S (signumEquiv hm φ) = -ofSignum hm S φ := sorry

/-- **[Bra19, §3], p. 5**: for a signumdistribution `ˢU` the associated distribution `ˢU^∧` is
given by `⟨ˢU^∧, φ⟩ = −⟨ˢU, ωφ⟩` for all `φ ∈ D(ℝ^m)`. -/
theorem wedge_apply {m : ℕ} (hm : 0 < m) (U : SignumDistribution m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : ofSignum hm U φ = -U (signumEquiv hm φ) := sorry

/-- **[Bra19, §3], p. 5**: `T^{∨∧} = T`. -/
theorem vee_wedge {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    ofSignum hm (toSignum hm T) = T := sorry

/-- **[Bra19, §3], p. 5**: `ˢS^{∧∨} = ˢS`. -/
theorem wedge_vee {m : ℕ} (hm : 0 < m) (S : SignumDistribution m) :
    toSignum hm (ofSignum hm S) = S := sorry

/-- **[Bra19, Proposition 1], p. 5**: given the distribution `T`, its associated
signumdistribution `T^∨` is uniquely determined: a signumdistribution `ˢS` with
`⟨ˢS, ωφ⟩ = −⟨T, φ⟩` for all `φ` is `T^∨`. -/
theorem proposition_1 {m : ℕ} (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    {S : SignumDistribution m} (hS : ∀ φ, S (signumEquiv hm φ) = -T φ) : S = toSignum hm T := sorry

/-- **[Bra19, Example 1, (8)], p. 6**: the signumdistribution `δ^∨` associated to the delta
distribution satisfies `⟨δ^∨, ωφ⟩ = −⟨δ, φ⟩ = −φ(0)` for all test functions `φ ∈ D(ℝ^m)`. -/
theorem example_1 {m : ℕ} (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    toSignum hm (deltaLinear m) (signumEquiv hm φ) = -φ 0 := sorry

end CliffordAnalysis.Comparator.Bra19
