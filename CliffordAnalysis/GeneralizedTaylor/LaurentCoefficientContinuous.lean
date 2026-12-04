/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficientTube
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Theorem 5.4.2 for continuous test functions

[DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276], `q = 1`, `p = n + 1`, in the `(x₀, x)`
model. `GeneralizedTaylor/LaurentCoefficientTube.lean` proves that, under the weak limits
`ρⱼ^{n+k} ⟨θ, f^i_{ρⱼ}⟩ → T^i(θ)`, the tube flux `∫_{∂V} ψ dσ f` of `ψ = GCK_k[φ Pₖ]˜` is
`T²(φ)` for every real polynomial `φ`. A general test function has no generalized CK
extension `T_k⁻¹(φ)` unless it is analytic, so the source's `⟨L_k(f), φ⟩` for continuous `φ` is
read as the continuous extension of the tube-flux functional from the polynomials, which are
dense in `C([c, d])` (Weierstrass):

* `iteratedDeriv_polynomial_eval`, `iteratedDeriv_polynomial_eval_eq_zero` — `φ⁽ʲ⁾` of a
  polynomial function, `0` beyond the degree.
* `exists_generalizedLaurentCoefficient_continuous` — **Theorem 5.4.2 for continuous test
  functions**: the weak limit `T²` is a continuous linear functional on `C([c, d])`
  (Banach–Steinhaus, `continuousLinearMapOfTendsto`), it agrees with the tube flux `⟨L_k(f), p⟩` on
  every polynomial `p`, and it is the only continuous linear functional doing so
  (`polynomialFunctions_closure_eq_top`): the generalized Laurent coefficient, extended by
  continuity to `C([c, d])`, is the weak limit of `ρ^{k+p−1} f²_ρ`.

## Deviations from the source

The source's test functions are analytic on a neighbourhood of `K`, and `L_k(f)` is an analytic
functional; here `L_k(f)` is defined on polynomial test functions by the tube flux and extended by
continuity in the sup norm of `[c, d]`, which the weak limit hypothesis makes possible. The
coefficient `Pₖ` is fixed, as in `GeneralizedTaylor/LaurentCoefficientTube.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory Polynomial
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The iterated derivatives of a polynomial function are the iterated formal derivatives. -/
theorem iteratedDeriv_polynomial_eval (p : ℝ[X]) :
    ∀ j, iteratedDeriv j (fun t => p.eval t) = fun t => (derivative^[j] p).eval t
  | 0 => by simp
  | j + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_polynomial_eval p j]
    funext t
    rw [Polynomial.deriv, Function.iterate_succ_apply']

theorem iteratedDeriv_polynomial_eval_eq_zero (p : ℝ[X]) (t : ℝ) :
    iteratedDeriv (p.natDegree + 1) (fun t => p.eval t) t = 0 := by
  rw [iteratedDeriv_polynomial_eval, iterate_derivative_eq_zero (Nat.lt_succ_self _)]
  simp

section Main

variable {k : ℕ} {P : CliffordPolynomial (n + 1)}
  {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

/-- **Theorem 5.4.2 for continuous test functions** [DSS92, II.5.4, Theorem 5.4.2 and its proof,
p. 276], `q = 1`, `p = n + 1`: under the hypotheses of `generalizedLaurentCoefficient_eq_of_tendsto`
(for every continuous `θ` on `[c, d]`), the weak limit `T²` is a continuous linear functional
on `C([c, d])`, equal on every real polynomial `p` to the tube flux `∫_{∂V} ψ dσ f` of
`ψ = GCK_k[p Pₖ]˜` (the source's `⟨L_k(f), p⟩`), and it is the only continuous linear functional
with this property. -/
theorem exists_generalizedLaurentCoefficient_continuous
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) {L : Set ℝ} (hL : IsClosed L)
    (hf : ContDiffOn ℝ 1 (ckCoordinates f) (ckAxisComplement (n + 1) L))
    (hfD : ∀ p ∈ ckAxisComplement (n + 1) L, smoothCKDirac f p = 0) {c d ρ₀ : ℝ} (hcd : c ≤ d)
    (hc : c ∉ L) (hd : d ∉ L) (hρ₀ : 0 < ρ₀) {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j)
    (hρ0 : Tendsto ρ atTop (𝓝[>] 0))
    {T₁ T₂ : C(Icc c d, ℝ) → EuclideanCliffordCoordinates (n + 1)}
    (h₁ : ∀ θ : C(Icc c d, ℝ), Tendsto (fun j => ρ j ^ (n + k) •
      ∫ t in c..d, IccExtend hcd θ t • tubeCoeffOne P f (ρ j) t) atTop (𝓝 (T₁ θ)))
    (h₂ : ∀ θ : C(Icc c d, ℝ), Tendsto (fun j => ρ j ^ (n + k) •
      ∫ t in c..d, IccExtend hcd θ t • tubeCoeffTwo P f (ρ j) t) atTop (𝓝 (T₂ θ))) :
    ∃ T : C(Icc c d, ℝ) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
      (∀ θ, T θ = T₂ θ) ∧
      (∀ p : ℝ[X], T (p.toContinuousMapOn (Icc c d)) =
        ckTubeFlux (generalizedCKOrderPolyRight (n + 1) k p.natDegree P fun t => p.eval t) f
            c d ρ₀) ∧
      ∀ S : C(Icc c d, ℝ) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
        (∀ p : ℝ[X], S (p.toContinuousMapOn (Icc c d)) =
          ckTubeFlux (generalizedCKOrderPolyRight (n + 1) k p.natDegree P fun t => p.eval t) f
              c d ρ₀) →
        S = T := by
  have hfc : ContinuousOn (ckCoordinates f) {p | p.2 ≠ 0} :=
    hf.continuousOn.mono fun p hp => Or.inl hp
  set Λ₂ : ℕ → C(Icc c d, ℝ) →L[ℝ] EuclideanCliffordCoordinates (n + 1) := fun j =>
    ρ j ^ (n + k) • tubeTestPairing hcd (continuous_tubeCoeff P hfc (hρ j)).2.continuousOn
    with hΛ₂
  have hlim : Tendsto (fun j θ => Λ₂ j θ) atTop (𝓝 T₂) := by
    refine tendsto_pi_nhds.2 fun θ => ?_
    simpa [hΛ₂, tubeTestPairing_apply] using h₂ θ
  set T := continuousLinearMapOfTendsto Λ₂ hlim with hT
  have hTapp : ∀ θ, T θ = T₂ θ := fun θ => rfl
  have hpoly : ∀ p : ℝ[X], T (p.toContinuousMapOn (Icc c d)) =
      ckTubeFlux (generalizedCKOrderPolyRight (n + 1) k p.natDegree P fun t => p.eval t) f c d
          ρ₀ := by
    intro p
    have hφ : ContDiff ℝ ∞ fun t => p.eval t := by
      simpa [Polynomial.aeval_def] using p.contDiff_aeval (𝕜 := ℝ) ∞
    have e := generalizedLaurentCoefficient_eq_of_tendsto (N := p.natDegree) hP hφ
      (iteratedDeriv_polynomial_eval_eq_zero p) hL hf hfD hcd hc hd hρ₀ hρ hρ0 h₁ h₂
    rw [e, hTapp]
    rfl
  refine ⟨T, hTapp, hpoly, fun S hS => ?_⟩
  have hdense : Dense (polynomialFunctions (Icc c d) : Set C(Icc c d, ℝ)) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
      polynomialFunctions_closure_eq_top]
    rfl
  have hext : ⇑S = ⇑T := Continuous.ext_on hdense S.continuous T.continuous fun x hx => by
    obtain ⟨q, -, rfl⟩ := hx
    exact (hS q).trans (hpoly q).symm
  exact ContinuousLinearMap.ext fun x => congrFun hext x

end Main

end CliffordAnalysis
