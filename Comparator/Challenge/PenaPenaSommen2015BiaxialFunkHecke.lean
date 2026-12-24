/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polyaxial.BiaxialDirac
public import CliffordAnalysis.Polyaxial.FueterFunkHeckePower
public import CliffordAnalysis.Polyaxial.FueterFunkHeckeExamples
public import CliffordAnalysis.Spherical.FunkHeckeIntegrable

/-!
# The comparator challenge: [PS15]

Generated from `CliffordAnalysis/Literature/PenaPenaSommen2015BiaxialFunkHecke.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set Complex

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.PS15

/-! ## §1 -/

/-- **[PS15, p. 2]**: `Δ = ∂²ₓ₀ + Δ_X = (∂ₓ₀ + ∂_X)(∂ₓ₀ − ∂_X)`, on CK polynomials. -/
theorem section_1_laplace {m : ℕ} (f : CKPolynomial m) :
    ckDirac (ckConjugateDirac f) = ckLaplacian f := sorry

/-- **[PS15, Theorem 1], p. 2** ([Som00, Theorem 1]): for odd `m`, `u + iv` holomorphic on an open
`Ξ ⊂ ℂ₊` and `Pₖ` homogeneous monogenic of degree `k`, `Δ^{k+(m−1)/2} [(u(x₀, R) + (X/R) v(x₀, R))
Pₖ(X)]` is monogenic in `Ω = {(x₀, X) : (x₀, R) ∈ Ξ}`. -/
theorem theorem_1 {m : ℕ} (hm : Odd m) {k : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + (m - 1) / 2]
      (radialAxialMul m (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize m P)))
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS15, p. 3]**: the axial monogenic functions `(A(x₀, R) + (X/R) B(x₀, R)) Pₖ(X)`, `A`, `B`
of class `C¹`, `Pₖ ≠ 0`, satisfy the Vekua-type system `∂ₓ₀A − ∂_R B = ((2k + m − 1)/R) B`,
`∂_R A + ∂ₓ₀B = 0`. -/
theorem section_1_vekua {m k : ℕ} (hm : 0 < m) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 1) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hP0 : P ≠ 0) {A B : (Fin 2 → ℝ) → ℝ}
    (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (h : ∀ x ∈ radialAxialDomain m Ξ,
      smoothCKDirac (radialAxialMul m A B (cliffordPolynomialRealize m P)) x = 0) :
    (∀ s ∈ Ξ, coordDeriv 0 A s - coordDeriv 1 B s = (2 * k + m - 1) / s 1 * B s) ∧
      ∀ s ∈ Ξ, coordDeriv 1 A s + coordDeriv 0 B s = 0 := sorry

/-! ## §2 -/

/-- **[PS15, p. 3]**: `∂_X = ∂ₓ + ∂_y`. -/
theorem section_2_dirac {p q : ℕ} (f : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q))
    (X : EuclideanPoint (p + q)) :
    smoothDirac f X =
      smoothBlockDirac (firstBlock p q) f X + smoothBlockDirac (secondBlock p q) f X := sorry

/-- **[PS15, Lemma 1], p. 4**: for `M`, `N` of class `C¹` on an open `Ξ` of the upper half plane,
`(M(θ, ρ) − tν N(θ, ρ)) Pℓ(y)` is a null solution of `⟨t, ∂ₓ⟩ − t∂_y` iff
`∂_θM − ∂_ρN = ((2ℓ + q − 1)/ρ) N` and `∂_ρM + ∂_θN = 0` (3). -/
theorem lemma_1 {p q : ℕ} (hq : 0 < q) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 1) {ℓ : ℕ} {P : CliffordPolynomial q}
    (hP : P ∈ homogeneousMonogenicSubmodule q ℓ) (hP0 : P ≠ 0) (t : unitSphere p)
    {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ 1 M Ξ) (hN : ContDiffOn ℝ 1 N Ξ) :
    (∀ X ∈ axisDomain q t Ξ, axisDirac t (axisMul t M N (cliffordPolynomialRealize q P)) X = 0) ↔
      (∀ s ∈ Ξ, coordDeriv 0 M s - coordDeriv 1 N s = (2 * ℓ + q - 1) / s 1 * N s) ∧
        ∀ s ∈ Ξ, coordDeriv 1 M s + coordDeriv 0 N s = 0 := sorry

/-- **[PS15, proof of Lemma 1], p. 4**: `(⟨t, ∂ₓ⟩ − t∂_y)[(M − tνN) Pℓ]
= [∂_θM − ∂_ρN − ((2ℓ + q − 1)/ρ) N − tν(∂_ρM + ∂_θN)] Pℓ`. -/
theorem lemma_1_proof {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1)
    {ℓ : ℕ} {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ)
    (t : unitSphere p) {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ 1 M Ξ)
    (hN : ContDiffOn ℝ 1 N Ξ) :
    EqOn (axisDirac t (axisMul t M N (cliffordPolynomialRealize q P)))
      (axisMul t (fun s => coordDeriv 0 M s - coordDeriv 1 N s - (q + 2 * ℓ - 1) / s 1 * N s)
        (fun s => coordDeriv 0 N s + coordDeriv 1 M s) (cliffordPolynomialRealize q P))
      (axisDomain q t Ξ) := sorry

/-- **[PS15, Remark 1], p. 5**: a null solution of `⟨t, ∂ₓ⟩ − t∂_y` of the form (2) is monogenic. -/
theorem remark_1 {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1)
    {ℓ : ℕ} {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ)
    (t : unitSphere p) {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ 1 M Ξ)
    (hN : ContDiffOn ℝ 1 N Ξ)
    (h : ∀ X ∈ axisDomain q t Ξ, axisDirac t (axisMul t M N (cliffordPolynomialRealize q P))
        X = 0) :
    ∀ X ∈ axisDomain q t Ξ, smoothDirac (axisMul t M N (cliffordPolynomialRealize q P)) X = 0 := sorry

/-- **[PS15, (4)], p. 5**: `⟨s, ∂ₓ⟩ f(θ, y) = ⟨s, t⟩ ∂_θ f`, which vanishes for `s ⊥ t`. -/
theorem equation_4 {p q : ℕ} {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) (s : EuclideanPoint p) :
    ∑ i, s i • smoothPartial (Fin.castAdd q i) (axisPull t F) X =
      (s ⬝ᵥ spherePoint t) • axisPull t (ckDirDeriv F (1, 0)) X := sorry

/-- **[PS15, Remark 1], p. 5**: on functions of `(θ, y)`, `∂_X = t(⟨t, ∂ₓ⟩ − t∂_y)`. -/
theorem remark_1_dirac {p q : ℕ} {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {X : EuclideanPoint (p + q)}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (axisProj q t X)) :
    smoothDirac (axisPull t F) X = axisVector q t * axisDirac t (axisPull t F) X := sorry

/-- **[PS15, Lemma 2 (i)], p. 5**: `∂²ₓⱼ (xⱼ⁻¹∂ₓⱼ)ⁿ h = (xⱼ⁻¹∂ₓⱼ)ⁿ ∂²ₓⱼ h − 2n (xⱼ⁻¹∂ₓⱼ)ⁿ⁺¹ h`. -/
theorem lemma_2_i {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((invCoordDeriv j)^[n] f)))
      (fun t => (invCoordDeriv j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (invCoordDeriv j)^[n + 1] f t) Ω := sorry

/-- **[PS15, Lemma 2 (ii)], p. 5**:
`∂²ₓⱼ (∂ₓⱼ xⱼ⁻¹)ⁿ h = (∂ₓⱼ xⱼ⁻¹)ⁿ ∂²ₓⱼ h − 2n (∂ₓⱼ xⱼ⁻¹)ⁿ⁺¹ h`. -/
theorem lemma_2_ii {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((derivInvCoord j)^[n] f)))
      (fun t => (derivInvCoord j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (derivInvCoord j)^[n + 1] f t) Ω := sorry

/-- **[PS15, Lemma 2 (iii)], p. 5**: `∂ₓⱼ (xⱼ⁻¹∂ₓⱼ)ⁿ h = (∂ₓⱼ xⱼ⁻¹)ⁿ ∂ₓⱼ h`. -/
theorem lemma_2_iii {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn ((derivInvCoord j)^[n] (coordDeriv j f)) (coordDeriv j ((invCoordDeriv j)^[n] f)) Ω := sorry

/-- **[PS15, Lemma 2 (iv)], p. 5**:
`(xⱼ⁻¹∂ₓⱼ)ⁿ ∂ₓⱼ h − ∂ₓⱼ (∂ₓⱼ xⱼ⁻¹)ⁿ h = (2n/xⱼ) (∂ₓⱼ xⱼ⁻¹)ⁿ h`. -/
theorem lemma_2_iv {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (fun t => (invCoordDeriv j)^[n] (coordDeriv j f) t -
        coordDeriv j ((derivInvCoord j)^[n] f) t)
      (fun t => 2 * n / t j * (derivInvCoord j)^[n] f t) Ω := sorry

/-- **[PS15, Lemma 3], p. 5**, first formula: for `h` harmonic on an open `Ξ` of the upper half
plane, `(⟨t, ∂ₓ⟩² + Δ_y)ⁿ (h Pℓ) = ∏ⱼ₌₁ⁿ (2ℓ + q − (2j − 1)) ((ρ⁻¹∂_ρ)ⁿ h) Pℓ`. -/
theorem lemma_3_i {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1)
    {ℓ : ℕ} {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ)
    (t : unitSphere p) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ 2 h Ξ)
    (hΔ : ∀ s ∈ Ξ, planarLaplacian h s = 0) (n : ℕ) :
    EqOn ((axisLaplacian t)^[n] (axisMul t h 0 (cliffordPolynomialRealize q P)))
      (axisMul t (fun s => lemmaTwoCoeff (2 * ℓ + q - 1) n * (invCoordDeriv 1)^[n] h s) 0
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := sorry

/-- **[PS15, Lemma 3], p. 5**, second formula:
`(⟨t, ∂ₓ⟩² + Δ_y)ⁿ (h ν Pℓ) = ∏ⱼ₌₁ⁿ (2ℓ + q − (2j − 1)) ((∂_ρ ρ⁻¹)ⁿ h) ν Pℓ`. -/
theorem lemma_3_ii {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1)
    {ℓ : ℕ} {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ)
    (t : unitSphere p) {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ 2 h Ξ)
    (hΔ : ∀ s ∈ Ξ, planarLaplacian h s = 0) (n : ℕ) :
    EqOn ((axisLaplacian t)^[n] (axisUnitMul t h (cliffordPolynomialRealize q P)))
      (axisUnitMul t (fun s => lemmaTwoCoeff (2 * ℓ + q - 1) n * (derivInvCoord 1)^[n] h s)
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := sorry

/-- **[PS15, (5)], p. 6**: `(⟨t, ∂ₓ⟩² + Δ_y)(g Pℓ) = (∂²_θ g + ∂²_ρ g + (2ℓ + q − 1) ∂_ρ g/ρ) Pℓ`.
-/
theorem equation_5 {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1)
    {ℓ : ℕ} {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ)
    (t : unitSphere p) {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g Ξ) :
    EqOn (axisLaplacian t (axisMul t g 0 (cliffordPolynomialRealize q P)))
      (axisMul t (planeRadialLaplacian (2 * ℓ + q - 1) g) 0 (cliffordPolynomialRealize q P))
      (axisDomain q t Ξ) := sorry

/-- **[PS15, (6)], p. 6**:
`(⟨t, ∂ₓ⟩² + Δ_y)(g ν Pℓ) = (∂²_θ g + ∂²_ρ g + (2ℓ + q − 1) ∂_ρ (g/ρ)) ν Pℓ`. -/
theorem equation_6 {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (hpos : ∀ s ∈ Ξ, 0 < s 1)
    {ℓ : ℕ} {P : CliffordPolynomial q} (hP : P ∈ homogeneousMonogenicSubmodule q ℓ)
    (t : unitSphere p) {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ 2 g Ξ) :
    EqOn (axisLaplacian t (axisUnitMul t g (cliffordPolynomialRealize q P)))
      (axisUnitMul t (planeRadialLaplacian' (2 * ℓ + q - 1) g) (cliffordPolynomialRealize q P))
      (axisDomain q t Ξ) := sorry

/-- **[PS15, Theorem 2], p. 7**: for `q` odd and `u + iv` holomorphic on an open `Ξ` of the upper
half plane, `(⟨t, ∂ₓ⟩² + Δ_y)^{ℓ+(q−1)/2} [(u(θ, ρ) − tν v(θ, ρ)) Pℓ(y)]` is a null solution of
`⟨t, ∂ₓ⟩ − t∂_y` in `Ω = {(x, y) : (θ, ρ) ∈ Ξ}`. -/
theorem theorem_2 {p q : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ) (hq : Odd q) {ℓ : ℕ} {P : CliffordPolynomial q}
    (hP : P ∈ homogeneousMonogenicSubmodule q ℓ) (t : unitSphere p) :
    ∀ X ∈ axisDomain q t (planeToC ⁻¹' Ξ), axisDirac t ((axisLaplacian t)^[ℓ + (q - 1) / 2]
      (axisMul t (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize q P))) X = 0 := sorry

/-- **[PS15, Theorem 2 with Remark 1]**: for `q` odd and `u + iv` holomorphic,
`(Δₓ + Δ_y)^{ℓ+(q−1)/2} [(u(θ, ρ) − tν v(θ, ρ)) Pℓ(y)]` is monogenic in `Ω`. -/
theorem theorem_2_monogenic {p q : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ) (hq : Odd q) {ℓ : ℕ} {P : CliffordPolynomial q}
    (hP : P ∈ homogeneousMonogenicSubmodule q ℓ) (t : unitSphere p) :
    SmoothMonogenicOnNhd (smoothLaplacian^[ℓ + (q - 1) / 2]
      (axisMul t (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize q P)))
      (axisDomain q t (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS15, proof of Theorem 2], p. 7**: for `q = 2M + 1` and `u + iv` satisfying the
Cauchy–Riemann equations, `(⟨t, ∂ₓ⟩² + Δ_y)^{ℓ+M} [(u − tνv) Pℓ] = (2ℓ + q − 1)!! (M' − tνN') Pℓ`
with `M' = (ρ⁻¹∂_ρ)^{ℓ+M} u`, `N' = (∂_ρ ρ⁻¹)^{ℓ+M} v`. -/
theorem theorem_2_closed_form {p q : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, 0 < s 1) {M ℓ : ℕ} (hqM : q = 2 * M + 1) {P : CliffordPolynomial q}
    (hP : P ∈ homogeneousMonogenicSubmodule q ℓ) (t : unitSphere p) {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 u s - coordDeriv 1 v s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 v s + coordDeriv 1 u s = 0) :
    EqOn ((axisLaplacian t)^[ℓ + M] (axisMul t u v (cliffordPolynomialRealize q P)))
      (axisMul t (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (invCoordDeriv 1)^[ℓ + M] u s)
        (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) * (derivInvCoord 1)^[ℓ + M] v s)
        (cliffordPolynomialRealize q P)) (axisDomain q t Ξ) := sorry

/-- **[PS15, proof of Theorem 2], p. 7**: `M' = (ρ⁻¹∂_ρ)ᴷ u`, `N' = (∂_ρ ρ⁻¹)ᴷ v` satisfy the
Vekua-type system (3), `∂_θM' − ∂_ρN' = (2K/ρ) N'`, `∂_ρM' + ∂_θN' = 0`, `2K = 2ℓ + q − 1`. -/
theorem theorem_2_vekua {K : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ s ∈ Ξ, s 1 ≠ 0) {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ) (h₁ : ∀ s ∈ Ξ, coordDeriv 0 u s - coordDeriv 1 v s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 v s + coordDeriv 1 u s = 0) :
    (∀ s ∈ Ξ, coordDeriv 0 ((invCoordDeriv 1)^[K] u) s - coordDeriv 1 ((derivInvCoord 1)^[K] v) s =
      2 * K / s 1 * (derivInvCoord 1)^[K] v s) ∧
    (∀ s ∈ Ξ, coordDeriv 0 ((derivInvCoord 1)^[K] v) s
        + coordDeriv 1 ((invCoordDeriv 1)^[K] u) s = 0) := sorry

/-! ## §3 -/

/-- **[PS15, p. 8]**: the Gegenbauer polynomials satisfy the recurrence
`k Cₖ^λ = 2(k + λ − 1) t C_{k−1}^λ − (k + 2λ − 2) C_{k−2}^λ`, with `k + 2` for `k`. -/
theorem section_3_recurrence (μ : ℝ) (k : ℕ) :
    Polynomial.C ((k : ℝ) + 2) * gegenbauerPolynomial μ (k + 2) =
      Polynomial.C (2 * ((k : ℝ) + 1 + μ)) * Polynomial.X * gegenbauerPolynomial μ (k + 1) -
        Polynomial.C ((k : ℝ) + 2 * μ) * gegenbauerPolynomial μ k := sorry

/-- **[PS15, p. 8]**: the Gegenbauer polynomials are orthogonal on `[−1, 1]` for the weight
`(1 − t²)^{λ−1/2}`. -/
theorem section_3_orthogonal {μ : ℝ} (hμ : -1 / 2 < μ) {k l : ℕ} (hkl : k ≠ l) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) *
      ((gegenbauerPolynomial μ k).eval t * (gegenbauerPolynomial μ l).eval t) = 0 := sorry

/-- **[PS15, Theorem 3], p. 8 (Funk–Hecke's formula)**: for `p ≥ 3`,
`∫_{−1}^{1} |F(t)| (1 − t²)^{(p−3)/2} dt < ∞`, `ξ ∈ S^{p−1}` and `Yₖ` a spherical harmonic of order
`k`, `∫ F(⟨ξ, η⟩) Yₖ(η) dS(η) = Yₖ(ξ) |S^{p−2}| Cₖ(1)⁻¹ ∫_{−1}^{1} F(t) Cₖ(t)(1 −
t²)^{(p−3)/2} dt`. -/
theorem theorem_3 {p : ℕ} (hp : 3 ≤ p) {F : ℝ → ℝ}
    (hF : MeasureTheory.IntegrableOn (fun t => F t * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2))
      (Ioo (-1) 1))
    {k : ℕ} {Y : unitSphere p → ℝ} (hY : Y ∈ sphericalHarmonicSubmodule p k) (ξ : unitSphere p) :
    ∫ η, F (inner ℝ (η : EuclideanSpace ℝ (Fin p)) ξ) * Y η ∂sphereMeasure p =
      Y ξ * (sphereMeasure (p - 1)).real univ *
        ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval 1)⁻¹ *
          ∫ t in (-1 : ℝ)..1, F t * (gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval t *
            (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) := sorry

/-- **[PS15, p. 8]**: for `Pₖ` with values in `ℝ⁺_{0,p}`, `Pₖ(x) Pℓ(y) = Pℓ(y) Pₖ(x)`. -/
theorem section_3_commute {p q : ℕ} {a : EuclideanCliffordAlgebra p}
    (ha : a ∈ CliffordAlgebra.even (euclideanQuadraticForm p)) (b : EuclideanCliffordAlgebra q) :
    firstBlockHom p q a * secondBlockHom p q b = secondBlockHom p q b * firstBlockHom p q a := sorry

/-- **[PS15, Theorem 4], p. 8 (Fueter–Funk–Hecke theorem)**: for `p ≥ 3`, `q` odd, `h = u + iv`
holomorphic on an open `Ξ` of the upper half plane invariant under `(r, ρ) ↦ (rt, ρ)`,
`t ∈ [−1, 1]`, and `Pₖ`, `Pℓ` homogeneous monogenic with values in `ℝ⁺_{0,p}`, `ℝ⁺_{0,q}`,
`Ft_{p,q}[h, Pₖ, Pℓ] = (Δₓ + Δ_y)^{ℓ+(q−1)/2} [(A(r, ρ) − ων B(r, ρ)) Pₖ(x) Pℓ(y)]` is monogenic
in `Ω = {(x, y) : (r, ρ) ∈ Ξ}`, `A`, `B` as in (7), (8). -/
@[nolint unusedArguments]
theorem theorem_4 {p q : ℕ} (hp : 3 ≤ p) (hq : Odd q) {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hinv : ∀ z ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξ) {k ℓ : ℕ} {Pk : CliffordPolynomial p}
    (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hPk' : ∀ x, cliffordPolynomialRealize p Pk x ∈ CliffordAlgebra.even (euclideanQuadraticForm p))
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ)
    (_hPl' : ∀ y, cliffordPolynomialRealize q Pl y ∈ CliffordAlgebra.even
        (euclideanQuadraticForm q)) :
    SmoothMonogenicOnNhd (fueterFunkHecke p q ℓ k h Pk Pl)
        (biaxialDomain p q (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS15, proof of Theorem 4], p. 9**: on `Ω`, `(A − ωνB) Pₖ(x) Pℓ(y) = I(x, y)/|S^{p−2}|` with
`I(x, y) = ∫_{S^{p−1}} [(u(⟨x, t⟩, ρ) − tν v(⟨x, t⟩, ρ)) Pℓ(y)] Pₖ(t) dS(t)`: the Funk–Hecke step.
-/
theorem theorem_4_funk_hecke {p q : ℕ} (hp : 3 ≤ p) {Ξ : Set (Fin 2 → ℝ)}
    (hinv : ∀ s ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, radialPlanePoint (a * s 0) (s 1) ∈ Ξ)
    {u v : (Fin 2 → ℝ) → ℝ} (hu : ContinuousOn u Ξ) (hv : ContinuousOn v Ξ) {k : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hPk' : ∀ x, cliffordPolynomialRealize p Pk x ∈ CliffordAlgebra.even (euclideanQuadraticForm p))
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) {X : EuclideanPoint (p + q)}
    (hX : X ∈ biaxialDomain p q Ξ) :
    biaxialMul q (funkHeckeA p k u) (fun r ρ => -funkHeckeB p k v r ρ)
        (cliffordPolynomialRealize p Pk) Pl X =
      cliffordParamIntegral (sphereMeasure p) fun t => fueterFunkHeckeKernel q u v
        (cliffordPolynomialRealize p Pk) Pl ((sphereMeasure (p - 1)).real univ)⁻¹
          (X, spherePoint t) := sorry

/-- **[PS15, proof of Theorem 4], p. 9**: `(∂ₓ + ∂_y)(Δₓ + Δ_y)^{ℓ+(q−1)/2} I = 0` in `Ω`. -/
theorem theorem_4_monogenic_integral {p q : ℕ} (hp : 0 < p) (hq : Odd q) {Ξ : Set ℂ}
    (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hinv : ∀ z ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξ) (Pk : CliffordPolynomial p) {ℓ : ℕ}
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) (c : ℝ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[ℓ + (q - 1) / 2] fun X =>
      cliffordParamIntegral (sphereMeasure p) fun t => fueterFunkHeckeKernel q (holPlaneRe h)
        (holPlaneIm h) (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) c
          (X, spherePoint t)) (biaxialDomain p q (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS15, proof of Theorem 4], p. 9**: on functions of `(θ, y)`, `Δₓ + Δ_y = ⟨t, ∂ₓ⟩² + Δ_y`. -/
theorem theorem_4_laplacian {p q : ℕ} {t : unitSphere p}
    {F : ℝ × EuclideanPoint q → EuclideanCliffordAlgebra q} {U : Set (ℝ × EuclideanPoint q)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ (ckCoordinates F) U) {X : EuclideanPoint (p + q)}
    (hX : axisProj q t X ∈ U) :
    smoothLaplacian (axisPull t F) X = axisLaplacian t (axisPull t F) X := sorry

/-- **[PS15, Remark 2], p. 10**, the form: on `Ω`, `Ft[h, Pₖ, Pℓ] = (M(r, ρ) + ων N(r, ρ)) Pₖ Pℓ`
with `M = A[𝒜]`, `N = −B[ℬ]` the transforms (7), (8) of `𝒜 = (2ℓ + q − 1)!! (ρ⁻¹∂_ρ)^{ℓ+(q−1)/2} u`
and `ℬ = (2ℓ + q − 1)!! (∂_ρ ρ⁻¹)^{ℓ+(q−1)/2} v`. -/
theorem remark_2_form {p q : ℕ} (hp : 3 ≤ p) {M ℓ k : ℕ} (hqM : q = 2 * M + 1) {Ξ : Set ℂ}
    (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hinv : ∀ z ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξ) {Pk : CliffordPolynomial p}
    (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hPk' : ∀ x, cliffordPolynomialRealize p Pk x ∈ CliffordAlgebra.even (euclideanQuadraticForm p))
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    EqOn (fueterFunkHecke p q ℓ k h Pk Pl)
      (biaxialMul q (funkHeckeA p k fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
          (invCoordDeriv 1)^[ℓ + M] (holPlaneRe h) s)
        (fun r ρ => -funkHeckeB p k (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
          (derivInvCoord 1)^[ℓ + M] (holPlaneIm h) s) r ρ)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS15, Remark 2], p. 10**: Theorem 4 produces biaxial monogenic functions
`(M(r, ρ) + ων N(r, ρ)) Pₖ(x) Pℓ(y)`, `M`, `N` real-valued satisfying the Vekua-type system
`∂_rM + ∂_ρN = −((2ℓ + q − 1)/ρ) N`, `∂_ρM − ∂_rN = ((2k + p − 1)/r) N` (off `r = 0`). -/
theorem remark_2 {p q : ℕ} (hp : 3 ≤ p) {M ℓ k : ℕ} (hqM : q = 2 * M + 1) {Ξ : Set ℂ}
    (hΞ : IsOpen Ξ) (hΞpos : ∀ z ∈ Ξ, 0 < z.im)
    (hinv : ∀ z ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξ)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξ) {Pk : CliffordPolynomial p}
    (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hPk' : ∀ x, cliffordPolynomialRealize p Pk x ∈ CliffordAlgebra.even (euclideanQuadraticForm p))
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    ∃ M N : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => M (s 0) (s 1)) (planeToC ⁻¹' Ξ ∩ {s | 0 < s 0}) ∧
      ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => N (s 0) (s 1)) (planeToC ⁻¹' Ξ ∩ {s | 0 < s 0}) ∧
      EqOn (fueterFunkHecke p q ℓ k h Pk Pl)
        (biaxialMul q M N (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
        (biaxialDomain p q (planeToC ⁻¹' Ξ)) ∧
      ∀ s ∈ planeToC ⁻¹' Ξ, 0 < s 0 →
        coordDeriv 0 (fun s => M (s 0) (s 1)) s + coordDeriv 1 (fun s => N (s 0) (s 1)) s =
            -((2 * ℓ + q - 1) / s 1 * N (s 0) (s 1)) ∧
          coordDeriv 1 (fun s => M (s 0) (s 1)) s - coordDeriv 0 (fun s => N (s 0) (s 1)) s =
            (2 * k + p - 1) / s 0 * N (s 0) (s 1) := sorry

/-! ## The powers of `z` -/

/-- **[PS15, p. 10]**: for `h(z) = z^{2n}`,
`u(rt, ρ) = ∑_{μ=0}^{n} (−1)^{n−μ} (2n choose 2μ) (rt)^{2μ} ρ^{2n−2μ}` and
`v(rt, ρ) = ∑_{μ=0}^{n−1} (−1)^{n−μ−1} (2n choose 2μ+1) (rt)^{2μ+1} ρ^{2n−2μ−1}`. -/
theorem powers_u_v (n : ℕ) (r t ρ : ℝ) :
    holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) =
        ∑ μ ∈ Finset.range (n + 1), (-1) ^ (n - μ) * ((2 * n).choose (2 * μ) : ℝ) *
          (r * t) ^ (2 * μ) * ρ ^ (2 * n - 2 * μ) ∧
      holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) =
        ∑ μ ∈ Finset.range n, (-1) ^ (n - μ - 1) * ((2 * n).choose (2 * μ + 1) : ℝ) *
          (r * t) ^ (2 * μ + 1) * ρ ^ (2 * n - 2 * μ - 1) := sorry

/-- **[PS15, p. 10]**: `u(rt, ρ) Cₖ(t)` and `v(rt, ρ) C_{k+1}(t)` are even in `t` for `k` even and
odd for `k` odd. -/
theorem powers_parity {p : ℕ} (n k : ℕ) (r ρ t : ℝ) :
    holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * -t) ρ) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval (-t) =
      (-1) ^ k * (holPlaneRe (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval t) ∧
    holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * -t) ρ) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval (-t) =
      (-1) ^ k * (holPlaneIm (· ^ (2 * n)) (radialPlanePoint (r * t) ρ) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval t) := sorry

/-- **[PS15, p. 10]**: for `h(z) = z^{2n}` and `k` odd, `A(r, ρ) = B(r, ρ) = 0`. -/
theorem powers_odd {p : ℕ} (n : ℕ) {k : ℕ} (hk : Odd k) (r ρ : ℝ) :
    funkHeckeA p k (holPlaneRe (· ^ (2 * n))) r ρ = 0 ∧
      funkHeckeB p k (holPlaneIm (· ^ (2 * n))) r ρ = 0 := sorry

/-- **[PS15, p. 10]**: `∫_{−1}^{1} t^{2μ} Cₖ(t) (1 − t²)^{(p−3)/2} dt =
∫_{−1}^{1} t^{2μ+1} C_{k+1}(t) (1 − t²)^{(p−3)/2} dt = 0` for `0 ≤ μ < k/2`. -/
theorem powers_orthogonality {p : ℕ} (hp : 3 ≤ p) {k μ : ℕ} (h : 2 * μ < k) :
    ∫ t in (-1 : ℝ)..1, t ^ (2 * μ) * (gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval t *
        (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) = 0 ∧
      ∫ t in (-1 : ℝ)..1, t ^ (2 * μ + 1) *
        (gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval t *
          (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) = 0 := sorry

/-- **[PS15, pp. 10–11]**: for `h(z) = z^{2n}` and `k` even,
`A(r, ρ) = ∑_{μ=k/2}^{n} a_μ r^{2μ−k} ρ^{2n−2μ}`,
`B(r, ρ) = ∑_{μ=k/2}^{n−1} b_μ r^{2μ−k+1} ρ^{2n−2μ−1}` for real constants `a_μ`, `b_μ`. -/
theorem powers_sums {p : ℕ} (hp : 3 ≤ p) (n : ℕ) {k : ℕ} (hk : Even k) :
    ∃ a b : ℕ → ℝ, ∀ r ρ : ℝ, r ≠ 0 →
      funkHeckeA p k (holPlaneRe (· ^ (2 * n))) r ρ =
          ∑ μ ∈ Finset.Ico (k / 2) (n + 1), a μ * r ^ (2 * μ - k) * ρ ^ (2 * n - 2 * μ) ∧
        funkHeckeB p k (holPlaneIm (· ^ (2 * n))) r ρ =
          ∑ μ ∈ Finset.Ico (k / 2) n, b μ * r ^ (2 * μ - k + 1) * ρ ^ (2 * n - 2 * μ - 1) := sorry

/-- **[PS15, p. 11]**: for `h(z) = z^{2n}`, `A(r, ρ) − ων B(r, ρ)` is a homogeneous polynomial of
degree `2n − k` with real coefficients in `x`, `y` (where `A` is defined, `x ≠ 0` for `k ≥ 1`). -/
theorem powers_polynomial {p q : ℕ} (hp : 3 ≤ p) (n k : ℕ) :
    ∃ c : ℕ → ℝ, (∀ a, c a ≠ 0 → Even (2 * n - k) ∧ k ≤ 2 * n) ∧
      ∀ X : EuclideanPoint (p + q), (Real.sqrt (euclideanNormSq (firstBlockPart q X)) ≠ 0 ∨ k = 0) →
        funkHeckeA p k (holPlaneRe (· ^ (2 * n))) (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
            (Real.sqrt (euclideanNormSq (secondBlockPart p X))) • (1 : EuclideanCliffordAlgebra _) -
          funkHeckeB p k (holPlaneIm (· ^ (2 * n)))
            (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
            (Real.sqrt (euclideanNormSq (secondBlockPart p X))) •
              (firstBlockUnit q X * secondBlockUnit p X) =
        ∑ a ∈ Finset.range (2 * n - k + 1), c a •
          (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a *
            secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^ (2 * n - k - a)) := sorry

/-- **[PS15, p. 11]**: `Ft_{p,q}[zⁿ, Pₖ(x), Pℓ(y)](x, y) = H(x, y) Pₖ(x) Pℓ(y)` for `k − n` even and
`0` for `k − n` odd, `H` a homogeneous polynomial of degree `n − (k + 2ℓ + q − 1)` with real
coefficients in `x`, `y` if `n ≥ k + 2ℓ + q − 1` and zero otherwise. -/
theorem powers {p q : ℕ} (hp : 3 ≤ p) (hq : Odd q) (n : ℕ) {k ℓ : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hPk' : ∀ x, cliffordPolynomialRealize p Pk x ∈ CliffordAlgebra.even (euclideanQuadraticForm p))
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    ∃ c : ℕ → ℝ, (∀ a, c a ≠ 0 → Even (n - k) ∧ k + 2 * ℓ + q - 1 ≤ n) ∧
      EqOn (fueterFunkHecke p q ℓ k (· ^ n) Pk Pl)
        (fun X => (∑ a ∈ Finset.range (n - (k + 2 * ℓ + q - 1) + 1), c a •
            (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ a *
              secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^
                (n - (k + 2 * ℓ + q - 1) - a))) *
          firstBlockHom p q (cliffordPolynomialRealize p Pk (firstBlockPart q X)) *
          secondBlockHom p q (cliffordPolynomialRealize q Pl (secondBlockPart p X)))
        (biaxialDomain p q (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-! ## The examples -/

/-- **[PS15, Remark 2], p. 10**, corrected: `Ft_{3,3}[iz, 1, 1](x, y) = −4(1/ρ − x y/(3ρ³))`;
printed without the factor `−4`. -/
theorem remark_2_example_1 :
    EqOn (fueterFunkHecke 3 3 0 0 (fun z => I * z) 1 1)
      (fun X => (-4 : ℝ) • ((Real.sqrt (euclideanNormSq (secondBlockPart 3 X)))⁻¹ • 1 -
        (3 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3)⁻¹ •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-- **[PS15, Remark 2], p. 10**, as printed: the formula without the constant factor fails (see
`remark_2_example_1`). -/
theorem remark_2_example_1_printed :
    ¬ EqOn (fueterFunkHecke 3 3 0 0 (fun z => I * z) 1 1)
      (fun X => (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)))⁻¹ • 1 -
        (3 * Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 3)⁻¹ •
          (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-- **[PS15, Remark 2], p. 10**, corrected:
`Ft_{4,3}[iz⁴, P₁(x), 1](x, y) = −(π/2)((r² − 6ρ²)/ρ − (x y/(8ρ³))(r² + 8ρ²)) P₁(x)`; printed
without the factor `−π/2`. -/
theorem remark_2_example_2 {P : CliffordPolynomial 4}
    (hP : P ∈ homogeneousMonogenicSubmodule 4 1)
    (hP' : ∀ x, cliffordPolynomialRealize 4 P x ∈
      CliffordAlgebra.even (euclideanQuadraticForm 4)) :
    EqOn (fueterFunkHecke 4 3 0 1 (fun z => I * z ^ 4) P 1)
      (fun X => (-(Real.pi / 2)) •
        (((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
            6 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
              Real.sqrt (euclideanNormSq (secondBlockPart 4 X))) • 1 -
          ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
            8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
              (8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 3)) •
            (firstBlockHom 4 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 4 3 (CliffordAlgebra.ι _ (secondBlockPart 4 X)))) *
        firstBlockHom 4 3 (cliffordPolynomialRealize 4 P (firstBlockPart 3 X)))
      (biaxialDomain 4 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-- **[PS15, Remark 2], p. 10**, as printed: the formula without the constant factor fails (see
`remark_2_example_2`). -/
theorem remark_2_example_2_printed :
    ¬ ∀ P ∈ homogeneousMonogenicSubmodule 4 1,
      (∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize 4 P x) =
        cliffordPolynomialRealize 4 P x) →
      EqOn (fueterFunkHecke 4 3 0 1 (fun z => I * z ^ 4) P 1)
        (fun X =>
          (((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
              6 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
                Real.sqrt (euclideanNormSq (secondBlockPart 4 X))) • 1 -
            ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 2) /
                (8 * Real.sqrt (euclideanNormSq (secondBlockPart 4 X)) ^ 3)) •
              (firstBlockHom 4 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
                secondBlockHom 4 3 (CliffordAlgebra.ι _ (secondBlockPart 4 X)))) *
          firstBlockHom 4 3 (cliffordPolynomialRealize 4 P (firstBlockPart 3 X)))
        (biaxialDomain 4 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-- **[PS15, Remark 2], p. 10**, corrected:
`Ft_{3,3}[1/(1 + z²), 1, 1](x, y) = 2(4/((r² + (ρ + 1)²)(r² + (ρ − 1)²)) − ων(…))`, off `ρ = 1`;
printed without the factor `2`. -/
theorem remark_2_example_3 :
    EqOn (fueterFunkHecke 3 3 0 0 (fun z => 1 / (1 + z ^ 2)) 1 1)
      (fun X => (2 : ℝ) •
        ((4 / ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) • 1 -
          (2 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 1) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) *
              ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
                (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) +
            (Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1)) +
              Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1))) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2)) •
            (firstBlockUnit 3 X * secondBlockUnit 3 X)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im ∧ z.im ≠ 1})) := sorry

/-- **[PS15, Remark 2], p. 10**, as printed: the formula without the constant factor fails (see
`remark_2_example_3`). -/
theorem remark_2_example_3_printed :
    ¬ EqOn (fueterFunkHecke 3 3 0 0 (fun z => 1 / (1 + z ^ 2)) 1 1)
      (fun X =>
        (4 / ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
              (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) • 1 -
          (2 * (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 -
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2 + 1) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) *
              ((Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1) ^ 2) *
                (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 +
                  (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1) ^ 2))) +
            (Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) + 1)) +
              Real.arctan (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) /
                (Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) - 1))) /
            (Real.sqrt (euclideanNormSq (firstBlockPart 3 X)) ^ 2 *
              Real.sqrt (euclideanNormSq (secondBlockPart 3 X)) ^ 2)) •
            (firstBlockUnit 3 X * secondBlockUnit 3 X))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im ∧ z.im ≠ 1})) := sorry

/-- **[PS15, the powers of `z`], p. 11**, corrected:
`Ft_{3,3}[z⁴, 1, 1](x, y) = 16(x² + (2/3) x y − y²)`; printed without the factor `16`. -/
theorem powers_example_z4 :
    EqOn (fueterFunkHecke 3 3 0 0 (fun z => z ^ 4) 1 1)
      (fun X => (16 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 +
        (2 / 3 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
        secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-- **[PS15, the powers of `z`], p. 11**, as printed: the formula without the constant factor fails
(see `powers_example_z4`). -/
theorem powers_example_z4_printed :
    ¬ EqOn (fueterFunkHecke 3 3 0 0 (fun z => z ^ 4) 1 1)
      (fun X => firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 +
        (2 / 3 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
          secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
        secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2)
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-- **[PS15, the powers of `z`], p. 11**, corrected:
`Ft_{3,3}[z⁷, P₁(x), 1](x, y) = −8(3x⁴ + 4x³y − 14x²y² − (28/5)xy³ + 7y⁴) P₁(x)`; printed without
the factor `−8`. -/
theorem powers_example_z7 {P : CliffordPolynomial 3}
    (hP : P ∈ homogeneousMonogenicSubmodule 3 1)
    (hP' : ∀ x, cliffordPolynomialRealize 3 P x ∈
      CliffordAlgebra.even (euclideanQuadraticForm 3)) :
    EqOn (fueterFunkHecke 3 3 0 1 (fun z => z ^ 7) P 1)
      (fun X => (-8 : ℝ) •
        ((3 : ℝ) • firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 4 +
          (4 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 3 *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
          (14 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2) -
          (28 / 5 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
            secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 3) +
          (7 : ℝ) • secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 4) *
        firstBlockHom 3 3 (cliffordPolynomialRealize 3 P (firstBlockPart 3 X)))
      (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

/-- **[PS15, the powers of `z`], p. 11**, as printed: the formula without the constant factor fails
(see `powers_example_z7`). -/
theorem powers_example_z7_printed :
    ¬ ∀ P ∈ homogeneousMonogenicSubmodule 3 1,
      (∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize 3 P x) =
        cliffordPolynomialRealize 3 P x) →
      EqOn (fueterFunkHecke 3 3 0 1 (fun z => z ^ 7) P 1)
        (fun X =>
          ((3 : ℝ) • firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 4 +
            (4 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 3 *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X))) -
            (14 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) ^ 2 *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 2) -
            (28 / 5 : ℝ) • (firstBlockHom 3 3 (CliffordAlgebra.ι _ (firstBlockPart 3 X)) *
              secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 3) +
            (7 : ℝ) • secondBlockHom 3 3 (CliffordAlgebra.ι _ (secondBlockPart 3 X)) ^ 4) *
          firstBlockHom 3 3 (cliffordPolynomialRealize 3 P (firstBlockPart 3 X)))
        (biaxialDomain 3 3 (planeToC ⁻¹' {z | 0 < z.im})) := sorry

end CliffordAnalysis.Comparator.PS15
