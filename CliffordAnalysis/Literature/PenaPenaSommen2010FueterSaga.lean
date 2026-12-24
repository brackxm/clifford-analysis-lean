/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterHigherOrder

/-!
# [PS10]: Fueter's theorem: the saga continues

D. Peña Peña and F. Sommen, "Fueter's theorem: the saga continues," *Journal of Mathematical
Analysis and Applications* 365(1), 29–35, 2010, doi:10.1016/j.jmaa.2009.10.006 (read in the
preprint arXiv:0912.1635v1; page numbers below are the preprint's).

The paper's numbered results and its claim-making displays, stated as the paper states them, each
proved by one declaration of the library.  The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`),
the points `(x₀, x)` of `ℝ^{m+1}` (`ℝ × EuclideanPoint m`), the Cauchy–Riemann operator `∂ₓ₀ + ∂ₓ`
(`smoothCKDirac`, monogenicity on an open set `SmoothCKMonogenicOnNhd`) and the Laplacian `Δₓ`
(`smoothCKLaplacian`); `r = |x|`, `ω = x/r`.  A point `(t₁, t₂)` of the plane is a function
`Fin 2 → ℝ` (`radialPlanePoint t₁ t₂ = ![t₁, t₂]`); `∂ₜⱼ` is `coordDeriv j`, `Δ_z = ∂²ₜ₁ + ∂²ₜ₂` is
`planarLaplacian`; `D^r(n) = ((1/r)∂ᵣ)ⁿ` and `D̄^r(n)` are the iterates of `invCoordDeriv 1` and
`derivInvCoord 1` (in the variable `t₂ = r`).  The function `(u(x₀, r) + ω v(x₀, r)) Q(x)` is
`radialAxialMul m u v Q`, and `Ω̃ = {(x₀, x) : (x₀, r) ∈ Ξ}` is `radialAxialDomain m Ξ`.  For
`f : ℂ → ℂ`, `u(t₁, t₂) = Re f(t₁ + it₂)` and `v = Im f(t₁ + it₂)` are `holPlaneRe f`,
`holPlaneIm f`, and `Ξ ⊂ ℂ₊` is read in the plane as `planeToC ⁻¹' Ξ`.

Where the formal statements depart from the paper:

* the equation `∂_z̄ Δ_zᵖ f = 0` of Theorem 2 is stated, as the proof of the theorem writes it, as
  the Cauchy–Riemann system for `Δ_zᵖ u`, `Δ_zᵖ v` (p. 7), `f = u + iv` with `u`, `v` smooth;
* `d_{k,m}(j)` is `lemmaTwoCoeff (2k + m − 1) j = ∏_{i<j} (2k + m − 1 − 2i)`, and the constant
  `(2k + m − 1)!!` of the proof of Theorem 2 is `d_{k,m}(k + (m − 1)/2)`;
* Theorem 3 (the CK extension) is stated for polynomials, the case the paper uses: "analytic in
  `ℝᵐ`" with an extension "to `ℝ^{m+1}`" holds for entire data only; the series is the library's
  `∑ⱼ ckSeriesTerm j g`, `ckSeriesTerm j g = ((−x₀)ʲ/j!) ∂ₓʲ g`, finite for a polynomial;
* in Theorem 4, `m ≥ 1` (for `m = 0` there are no vector variables);
* of the chain `∂_z̄^{n+1} g = 0`, `∂_z̄^{n+1}(fg) = 0`, `∂_z̄ Δ_zⁿ(fg) = 0` in the proof of
  Theorem 5 (p. 9), the last is stated (`theorem_5_dbar_laplacian`); the first two are the steps
  of its proof (`Calculus/PlanarPolyanalytic.lean`), with `g` the polynomial `∑ⱼ cⱼ t₁ʲ (it₂)ⁿ⁻ʲ`
  of the CK extension;
* the domains are those of the paper: `Ξ` open in the upper half plane, so `Ω̃` misses the axis.

This file is [PS10]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Complex
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.PS10

/-- **[PS10, Theorem 1], p. 3** ([Som00, Theorem 1]): for odd `m`, `f = u + iv`
holomorphic on an open `Ξ ⊂ ℂ₊` and `Pₖ` homogeneous monogenic of degree `k`,
`Δₓ^{k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]` is monogenic in `Ω̃ = {x : (x₀, r) ∈ Ξ}`. -/
theorem theorem_1 {m : ℕ} (hm : Odd m) {k : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + (m - 1) / 2]
      (radialAxialMul m (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize m P)))
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  obtain ⟨M, rfl⟩ := hm
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul_holomorphic hΞ hΞpos hf hP

/-- **[PS10, Lemma 1 (i)], p. 4**: `∂²ₜⱼ Dₜⱼ(n){f} = Dₜⱼ(n){∂²ₜⱼ f} − 2n Dₜⱼ(n + 1){f}`. -/
theorem lemma_1_i {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((invCoordDeriv j)^[n] f)))
      (fun t => (invCoordDeriv j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (invCoordDeriv j)^[n + 1] f t) Ω :=
  coordDeriv_coordDeriv_invCoordDeriv_iterate hΩ hj hf n

/-- **[PS10, Lemma 1 (ii)], p. 4**: `∂²ₜⱼ D̄ₜⱼ(n){f} = D̄ₜⱼ(n){∂²ₜⱼ f} − 2n D̄ₜⱼ(n + 1){f}`. -/
theorem lemma_1_ii {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((derivInvCoord j)^[n] f)))
      (fun t => (derivInvCoord j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (derivInvCoord j)^[n + 1] f t) Ω :=
  coordDeriv_coordDeriv_derivInvCoord_iterate hΩ hj hf n

/-- **[PS10, Lemma 1 (iii)], p. 4**: `D̄ₜⱼ(n){∂ₜⱼ f} = ∂ₜⱼ Dₜⱼ(n){f}`. -/
theorem lemma_1_iii {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn ((derivInvCoord j)^[n] (coordDeriv j f)) (coordDeriv j ((invCoordDeriv j)^[n] f)) Ω :=
  derivInvCoord_iterate_coordDeriv hΩ hj hf n

/-- **[PS10, Lemma 1 (iv)], p. 4**: `Dₜⱼ(n){∂ₜⱼ f} − ∂ₜⱼ D̄ₜⱼ(n){f} = (2n/tⱼ) D̄ₜⱼ(n){f}`. -/
theorem lemma_1_iv {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (fun t => (invCoordDeriv j)^[n] (coordDeriv j f) t -
        coordDeriv j ((derivInvCoord j)^[n] f) t)
      (fun t => 2 * n / t j * (derivInvCoord j)^[n] f t) Ω :=
  invCoordDeriv_iterate_coordDeriv_sub hΩ hj hf n

/-- **[PS10, Lemma 2 (i)], p. 4**: for `g` smooth on an open `Ξ ⊂ ℝ²₊`,
`Δₓⁿ [g(x₀, r) Pₖ(x)] = (∑ⱼ d_{k,m}(j) C(n, j) D^r(j) Δ_zⁿ⁻ʲ g(x₀, r)) Pₖ(x)` in `Ω̃`. -/
theorem lemma_2_i {m k : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) (n : ℕ) :
    EqOn (smoothCKLaplacian^[n] (radialAxialMul m g 0 (cliffordPolynomialRealize m P)))
      (radialAxialMul m (fun t => ∑ j ∈ Finset.range (n + 1), lemmaTwoCoeff (2 * k + m - 1) j *
        n.choose j * (invCoordDeriv 1)^[j] (planarLaplacian^[n - j] g) t) 0
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) :=
  smoothCKLaplacian_iterate_radialAxialMul_left hΞ hΞpos hP hg n

/-- **[PS10, Lemma 2 (ii)], p. 4**:
`Δₓⁿ [g(x₀, r) ω Pₖ(x)] = (∑ⱼ d_{k,m}(j) C(n, j) D̄^r(j) Δ_zⁿ⁻ʲ g(x₀, r)) ω Pₖ(x)` in `Ω̃`. -/
theorem lemma_2_ii {m k : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) (n : ℕ) :
    EqOn (smoothCKLaplacian^[n] (radialAxialMul m 0 g (cliffordPolynomialRealize m P)))
      (radialAxialMul m 0 (fun t => ∑ j ∈ Finset.range (n + 1), lemmaTwoCoeff (2 * k + m - 1) j *
        n.choose j * (derivInvCoord 1)^[j] (planarLaplacian^[n - j] g) t)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) :=
  smoothCKLaplacian_iterate_radialAxialMul_right hΞ hΞpos hP hg n

/-- **[PS10, (1)], p. 5**: `Δₓ(g Pₖ) = (∂²ₓ₀ g + ∂²ᵣ g + (2k + m − 1) D^r(1){g}) Pₖ`. -/
theorem equation_1 {m k : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (smoothCKLaplacian (radialAxialMul m g 0 (cliffordPolynomialRealize m P)))
      (radialAxialMul m (planarLaplacian g + (2 * k + m - 1 : ℝ) • invCoordDeriv 1 g) 0
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) :=
  smoothCKLaplacian_radialAxialMul_left hΞ hΞpos hP hg

/-- **[PS10, (2)], p. 5**: `Δₓ(g ω Pₖ) = (∂²ₓ₀ g + ∂²ᵣ g + (2k + m − 1) D̄^r(1){g}) ω Pₖ`. -/
theorem equation_2 {m k : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (smoothCKLaplacian (radialAxialMul m 0 g (cliffordPolynomialRealize m P)))
      (radialAxialMul m 0 (planarLaplacian g + (2 * k + m - 1 : ℝ) • derivInvCoord 1 g)
        (cliffordPolynomialRealize m P)) (radialAxialDomain m Ξ) :=
  smoothCKLaplacian_radialAxialMul_right hΞ hΞpos hP hg

/-- **[PS10, Proposition 1], p. 6**: for odd `m` and `g` a solution of `Δ_zᵖ g = 0` (4) in
`Ξ ⊂ ℝ²₊`, `Δₓ^{k+(m−1)/2} (g Pₖ)` and `Δₓ^{k+(m−1)/2} (g ω Pₖ)` satisfy `Δₓᵖ F = 0` (3) in `Ω̃`. -/
theorem proposition_1 {m : ℕ} (hm : Odd m) {k : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ξ) (p : ℕ) (h : ∀ t ∈ Ξ, planarLaplacian^[p] g t = 0) :
    EqOn (smoothCKLaplacian^[p] (smoothCKLaplacian^[k + (m - 1) / 2]
        (radialAxialMul m g 0 (cliffordPolynomialRealize m P)))) 0 (radialAxialDomain m Ξ) ∧
    EqOn (smoothCKLaplacian^[p] (smoothCKLaplacian^[k + (m - 1) / 2]
        (radialAxialMul m 0 g (cliffordPolynomialRealize m P)))) 0 (radialAxialDomain m Ξ) := by
  obtain ⟨M, rfl⟩ := hm
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  exact smoothCKLaplacian_iterate_radialAxialMul_eq_zero hΞ hΞpos hP hg p h

/-- **[PS10, Theorem 2], p. 6**: for odd `m`, `f = u + iv` with `∂_z̄ Δ_zᵖ f = 0` in `Ξ ⊂ ℂ₊` — the
system `∂ₜ₁ Δ_zᵖ u − ∂ₜ₂ Δ_zᵖ v = 0`, `∂ₜ₁ Δ_zᵖ v + ∂ₜ₂ Δ_zᵖ u = 0` of its proof, p. 7 — and `Pₖ`
homogeneous monogenic of degree `k`, `Δₓ^{p+k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]` is monogenic
in `Ω̃`. -/
theorem theorem_2 {m : ℕ} (hm : Odd m) {k p : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1) {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] u) t - coordDeriv 1 (planarLaplacian^[p] v) t = 0)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] v) t + coordDeriv 1 (planarLaplacian^[p] u) t = 0)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[p + (k + (m - 1) / 2)]
      (radialAxialMul m u v (cliffordPolynomialRealize m P))) (radialAxialDomain m Ξ) := by
  obtain ⟨M, rfl⟩ := hm
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul hΞ hΞpos hP hu hv h₁ h₂

/-- **[PS10, Theorem 2, proof], p. 6**: `Δₓ^{p+k+(m−1)/2} [(u + ωv) Pₖ]
= (2k + m − 1)!! C(p + k + (m−1)/2, k + (m−1)/2) (A + ωB) Pₖ` with
`A = D^r(k + (m−1)/2){Δ_zᵖ u}`, `B = D̄^r(k + (m−1)/2){Δ_zᵖ v}`. -/
theorem theorem_2_closed_form {M k p : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1) {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] u) t - coordDeriv 1 (planarLaplacian^[p] v) t = 0)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] v) t + coordDeriv 1 (planarLaplacian^[p] u) t = 0)
    {P : CliffordPolynomial (2 * M + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (2 * M + 1) k) :
    EqOn (smoothCKLaplacian^[p + (k + M)]
        (radialAxialMul (2 * M + 1) u v (cliffordPolynomialRealize (2 * M + 1) P)))
      (radialAxialMul (2 * M + 1)
        (fun t => lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) * (p + (k + M)).choose (k + M) *
          (invCoordDeriv 1)^[k + M] (planarLaplacian^[p] u) t)
        (fun t => lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) * (p + (k + M)).choose (k + M) *
          (derivInvCoord 1)^[k + M] (planarLaplacian^[p] v) t)
        (cliffordPolynomialRealize (2 * M + 1) P)) (radialAxialDomain (2 * M + 1) Ξ) :=
  smoothCKLaplacian_iterate_radialAxialMul_eqOn_of_cauchyRiemann hΞ hΞpos hP hu hv h₁ h₂

/-- **[PS10, Theorem 2, proof], p. 7**: `A` and `B` satisfy the Vekua-type system
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`, with `2K = 2k + m − 1`. -/
theorem theorem_2_vekua {K p : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, t 1 ≠ 0) {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] u) t - coordDeriv 1 (planarLaplacian^[p] v) t = 0)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[p] v) t + coordDeriv 1 (planarLaplacian^[p] u) t = 0) :
    (∀ t ∈ Ξ, coordDeriv 0 ((invCoordDeriv 1)^[K] (planarLaplacian^[p] u)) t -
        coordDeriv 1 ((derivInvCoord 1)^[K] (planarLaplacian^[p] v)) t =
      2 * K / t 1 * (derivInvCoord 1)^[K] (planarLaplacian^[p] v) t) ∧
    (∀ t ∈ Ξ, coordDeriv 0 ((derivInvCoord 1)^[K] (planarLaplacian^[p] v)) t +
        coordDeriv 1 ((invCoordDeriv 1)^[K] (planarLaplacian^[p] u)) t = 0) :=
  vekua_of_cauchyRiemann hΞ hΞpos hu hv h₁ h₂ K

/-- **[PS10, Theorem 3], p. 8 (CK-extension theorem)**, monogenicity: `CK[g]` is monogenic. -/
theorem theorem_3_monogenic {m : ℕ} (g : CliffordPolynomial m) : ckDirac (ckExtension g) = 0 :=
  ckDirac_ckExtension g

/-- **[PS10, Theorem 3], p. 8**, extension: `CK[g](0, x) = g(x)`. -/
theorem theorem_3_extension {m : ℕ} (g : CliffordPolynomial m) :
    ckBoundaryEval (ckExtension g) = g :=
  ckBoundaryEval_ckExtension g

/-- **[PS10, Theorem 3], p. 8**, uniqueness: a monogenic extension of `g` is `CK[g]`. -/
theorem theorem_3_unique {m : ℕ} (g : CliffordPolynomial m) (F : CKPolynomial m)
    (hF : ckDirac F = 0) (hg : ckBoundaryEval F = g) : F = ckExtension g :=
  ckExtension_unique g F hF hg

/-- **[PS10, Theorem 3], p. 8**, the series: `CK[g] = ∑ⱼ ((−x₀)ʲ/j!) ∂ₓʲ g`. -/
theorem theorem_3_series {m : ℕ} (g : CliffordPolynomial m) :
    ckExtension g = ∑ j ∈ Finset.range (polynomialDiracNilpotenceIndex g + 1), ckSeriesTerm j g :=
  ckExtension_eq_sum g

/-- **[PS10, Theorem 4], p. 8 (Almansi–Fischer decomposition)**:
`P(k) = ⨁_{n ≤ k} xⁿ M⁺(k − n)`. -/
theorem theorem_4 {m : ℕ} (hm : 0 < m) (k : ℕ) :
    DirectSum.IsInternal fun n : Fin (k + 1) =>
      (positionMonogenicPiece m k n).comap
        ((homogeneousCliffordSubmodule m k).restrictScalars ℝ).subtype :=
  cliffordFischer_isInternal hm k

/-- **[PS10, Theorem 5], p. 8**: for odd `m`, `f = u + iv` holomorphic in an open `Ξ ⊂ ℂ₊` and
`Pₖ(x₀, x)` a homogeneous monogenic polynomial of degree `k` in `ℝ^{m+1}`,
`Δₓ^{k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x₀, x)]` is monogenic in `Ω̃`. -/
theorem theorem_5 {m : ℕ} (hm : Odd m) {k : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ) {P : CKPolynomial m}
    (hP : P ∈ homogeneousCKMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + (m - 1) / 2] fun p =>
        radialAxialMul m (holPlaneRe f) (holPlaneIm f) (fun _ => 1) p * ckRealize m P p)
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := by
  obtain ⟨M, rfl⟩ := hm
  rw [show (2 * M + 1 - 1) / 2 = M by omega]
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic_mul_ckRealize hΞ hΞpos hf hP

/-- **[PS10, Theorem 5, proof], p. 8**: `Pₖ(x₀, x) = CK[Pₖ(0, x)](x)`. -/
theorem theorem_5_ck {m : ℕ} (P : CKPolynomial m) (hP : ckDirac P = 0) :
    P = ckExtension (ckBoundaryEval P) :=
  eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero P hP

/-- **[PS10, Theorem 5, proof], p. 8**: the homogeneous monogenics of degree `k` in `ℝ^{m+1}` are
the direct sum of the `CK[xⁿ M⁺(k − n)]`, `n ≤ k`: each `Pₖ(x₀, x)` is `∑ₙ CK[xⁿ P_{k−n}]` with
unique `P_{k−n}`. -/
theorem theorem_5_decomposition {m : ℕ} (hm : 0 < m) (k : ℕ) :
    iSupIndep (ckPositionMonogenicPiece m k) ∧
      ⨆ n, ckPositionMonogenicPiece m k n = homogeneousCKMonogenicSubmodule m k :=
  ⟨ckPositionMonogenicPiece_iSupIndep hm k, iSup_ckPositionMonogenicPiece hm k⟩

/-- **[PS10, Theorem 5, proof], p. 9**, odd `n`: `∂ₓ(xⁿ P_{k−n}) = −(2k + m − n − 1) xⁿ⁻¹ P_{k−n}`.
-/
theorem theorem_5_dirac_odd {m k n : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m (k - n)) (hn : n ≤ k) (hodd : Odd n) :
    polynomialDirac (polynomialPositionPower n P) =
      -(((2 * k + m - n - 1 : ℕ) : ℝ) • polynomialPositionPower (n - 1) P) :=
  polynomialDirac_polynomialPositionPower_of_odd ((mem_homogeneousMonogenicSubmodule _).1 hP).1
    ((mem_homogeneousMonogenicSubmodule _).1 hP).2 hn hodd

/-- **[PS10, Theorem 5, proof], p. 9**, even `n`: `∂ₓ(xⁿ P_{k−n}) = −n xⁿ⁻¹ P_{k−n}`. -/
theorem theorem_5_dirac_even {m k n : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m (k - n)) (heven : Even n) :
    polynomialDirac (polynomialPositionPower n P) = -((n : ℝ) • polynomialPositionPower (n - 1) P) :=
  polynomialDirac_polynomialPositionPower_of_even ((mem_homogeneousMonogenicSubmodule _).1 hP).1
    ((mem_homogeneousMonogenicSubmodule _).1 hP).2 heven

/-- **[PS10, Theorem 5, proof], p. 9**: `CK[xⁿ P_{k−n}](x) = (∑ⱼ cⱼ x₀ʲ xⁿ⁻ʲ) P_{k−n}(x)`. -/
theorem theorem_5_ck_series {m l : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m l) (n : ℕ) (p : ℝ × EuclideanPoint m) :
    ckRealize m (ckExtension (polynomialPositionPower n P)) p =
      ∑ j ∈ Finset.range (n + 1), ((∏ i ∈ Finset.range j, positionPowerDiracConstant m l (n - i)) /
        (j.factorial : ℝ) * p.1 ^ j) •
          cliffordPolynomialRealize m (polynomialPositionPower (n - j) P) p.2 :=
  ckRealize_ckExtension_polynomialPositionPower ((mem_homogeneousMonogenicSubmodule _).1 hP).1
    ((mem_homogeneousMonogenicSubmodule _).1 hP).2 n p

/-- **[PS10, Theorem 5, proof], p. 9**: off the axis
`CK[xⁿ P_{k−n}](x) = (U(x₀, r) + ω V(x₀, r)) P_{k−n}(x)`, `U + iV = ∑ⱼ cⱼ t₁ʲ (it₂)ⁿ⁻ʲ`. -/
theorem theorem_5_axial {m l : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m l) (n : ℕ) {p : ℝ × EuclideanPoint m}
    (hx : euclideanNormSq p.2 ≠ 0) :
    ckRealize m (ckExtension (polynomialPositionPower n P)) p =
      radialAxialMul m (fun t => (planePolyFactor (ckPieceCoeff m l n) n t).re)
        (fun t => (planePolyFactor (ckPieceCoeff m l n) n t).im) (cliffordPolynomialRealize m P) p :=
  ckRealize_ckExtension_polynomialPositionPower_eq_radialAxialMul hP n hx

/-- **[PS10, Theorem 5, proof], p. 9**: `U` and `V` are homogeneous of degree `n` in `(x₀, r)`. -/
theorem theorem_5_homogeneous (c : ℕ → ℝ) (n : ℕ) (a : ℝ) (t : Fin 2 → ℝ) :
    planePolyFactor c n (a • t) = (a : ℂ) ^ n * planePolyFactor c n t :=
  planePolyFactor_smul c n a t

/-- **[PS10, Theorem 5, proof], p. 9**: for `f = u + iv` holomorphic in `Ξ` and
`g = ∑ⱼ cⱼ t₁ʲ (it₂)ⁿ⁻ʲ`, `∂_z̄ Δ_zⁿ (f g) = 0` in `Ξ`, in real and imaginary parts. -/
theorem theorem_5_dbar_laplacian {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 u t - coordDeriv 1 v t = 0)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 v t + coordDeriv 1 u t = 0) (c : ℕ → ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (planeMulRe (planePolyFactor c n) u v) Ξ ∧
      ContDiffOn ℝ ∞ (planeMulIm (planePolyFactor c n) u v) Ξ ∧
      (∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[n] (planeMulRe (planePolyFactor c n) u v)) t -
        coordDeriv 1 (planarLaplacian^[n] (planeMulIm (planePolyFactor c n) u v)) t = 0) ∧
      (∀ t ∈ Ξ, coordDeriv 0 (planarLaplacian^[n] (planeMulIm (planePolyFactor c n) u v)) t +
        coordDeriv 1 (planarLaplacian^[n] (planeMulRe (planePolyFactor c n) u v)) t = 0) :=
  cauchyRiemann_planarLaplacian_iterate_planeMul hΞ hu hv h₁ h₂ c n

end CliffordAnalysis.PS10
