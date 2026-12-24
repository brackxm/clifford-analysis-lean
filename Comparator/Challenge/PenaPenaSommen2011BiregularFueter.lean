/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.GeneralizedPower.BiregularFueter

/-!
# The comparator challenge: [PS11]

Generated from `CliffordAnalysis/Literature/PenaPenaSommen2011BiregularFueter.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set Complex

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.PS11

/-- **[PS11, Theorem 1], p. 3** ([Som00, Theorem 1]): for odd `m`, `f = u + iv` holomorphic
on an open `Ξ ⊂ ℂ₊` and `Pₖ` homogeneous monogenic of degree `k`,
`Δₓ^{k+(m−1)/2} [(u(x₀, r) + ω v(x₀, r)) Pₖ(x)]` is monogenic in `Ω = {x : (x₀, r) ∈ Ξ}`. -/
theorem theorem_1 {m : ℕ} (hm : Odd m) {k : ℕ} {Ξ : Set ℂ} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ z ∈ Ξ, 0 < z.im) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ξ)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + (m - 1) / 2]
      (radialAxialMul m (holPlaneRe f) (holPlaneIm f) (cliffordPolynomialRealize m P)))
      (radialAxialDomain m (planeToC ⁻¹' Ξ)) := sorry

/-- **[PS11, (1)], p. 3**: for a real `φ`, `∂ₓ(φg) = (∂ₓφ)g + φ(∂ₓg)`. -/
theorem equation_1 {m : ℕ} {φ : ℝ × EuclideanPoint m → ℝ}
    {g : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : ℝ × EuclideanPoint m}
    (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℝ (ckCoordinates g) x) :
    smoothCKDirac (fun q => φ q • g q) x =
      smoothCKDirac (fun q => φ q • (1 : EuclideanCliffordAlgebra m)) x * g x +
        φ x • smoothCKDirac g x := sorry

/-- **[PS11, (2)], p. 3**: for a real `φ`, `(φg)∂_y = g(∂_yφ) + φ(g∂_y)`. -/
theorem equation_2 {m : ℕ} {φ : ℝ × EuclideanPoint m → ℝ}
    {g : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {y : ℝ × EuclideanPoint m}
    (hφ : DifferentiableAt ℝ φ y) (hg : DifferentiableAt ℝ (ckCoordinates g) y) :
    smoothCKRightDirac (fun q => φ q • g q) y =
      g y * smoothCKRightDirac (fun q => φ q • (1 : EuclideanCliffordAlgebra m)) y +
        φ y • smoothCKRightDirac g y := sorry

/-- **[PS11, (3)], p. 3**: for a vector-valued `f = ∑ⱼ fⱼ eⱼ`,
`∂ₓ⃗(f g) = (∂ₓ⃗ f) g − f (∂ₓ⃗ g) − 2 ∑ⱼ fⱼ (∂ₓⱼ g)`. -/
theorem equation_3 {m : ℕ} {f : EuclideanPoint m → EuclideanPoint m}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothDirac (fun z => CliffordAlgebra.ι (euclideanQuadraticForm m) (f z) * g z) x =
      smoothDirac (fun z => CliffordAlgebra.ι (euclideanQuadraticForm m) (f z)) x * g x -
        CliffordAlgebra.ι (euclideanQuadraticForm m) (f x) * smoothDirac g x -
        (2 : ℝ) • ∑ j, f x j • smoothPartial j g x := sorry

/-- **[PS11, (4)], p. 3**: for a vector-valued `f = ∑ⱼ fⱼ eⱼ`,
`(g f)∂_y⃗ = g (f ∂_y⃗) − (g ∂_y⃗) f − 2 ∑ⱼ fⱼ (∂_{yⱼ} g)`. -/
theorem equation_4 {m : ℕ} {f : EuclideanPoint m → EuclideanPoint m}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {y : EuclideanPoint m}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (cliffordCoordinates g) y) :
    smoothRightDirac (fun z => g z * CliffordAlgebra.ι (euclideanQuadraticForm m) (f z)) y =
      g y * smoothRightDirac (fun z => CliffordAlgebra.ι (euclideanQuadraticForm m) (f z)) y -
        smoothRightDirac g y * CliffordAlgebra.ι (euclideanQuadraticForm m) (f y) -
        (2 : ℝ) • ∑ j, f y j • smoothPartial j g y := sorry

/-- **[PS11, Lemma 1 (i)], p. 4**: `∂²ₜⱼ Dₜⱼ(n){f} = Dₜⱼ(n){∂²ₜⱼ f} − 2n Dₜⱼ(n + 1){f}`. -/
theorem lemma_1_i {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((invCoordDeriv j)^[n] f)))
      (fun t => (invCoordDeriv j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (invCoordDeriv j)^[n + 1] f t) Ω := sorry

/-- **[PS11, Lemma 1 (ii)], p. 4**: `∂ₜⱼ Dₜⱼ(n − 1){f/tⱼ} = D^{tⱼ}(n){f}` for `n ≥ 1`. -/
theorem lemma_1_ii {d : ℕ} {j : Fin d} (f : (Fin d → ℝ) → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    coordDeriv j ((invCoordDeriv j)^[n - 1] fun t => f t / t j) = (derivInvCoord j)^[n] f := sorry

/-- **[PS11, Lemma 1 (iii)], p. 4**: `D^{tⱼ}(n){∂ₜⱼ f} = ∂ₜⱼ Dₜⱼ(n){f}`. -/
theorem lemma_1_iii {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn ((derivInvCoord j)^[n] (coordDeriv j f)) (coordDeriv j ((invCoordDeriv j)^[n] f)) Ω := sorry

/-- **[PS11, Lemma 1 (iv)], p. 4**: `Dₜⱼ(n){∂ₜⱼ f} − ∂ₜⱼ D^{tⱼ}(n){f} = (2n/tⱼ) D^{tⱼ}(n){f}`. -/
theorem lemma_1_iv {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (fun t => (invCoordDeriv j)^[n] (coordDeriv j f) t -
        coordDeriv j ((derivInvCoord j)^[n] f) t)
      (fun t => 2 * n / t j * (derivInvCoord j)^[n] f t) Ω := sorry

/-- **[PS11, Lemma 1 (v)], p. 4**: `∂²ₜⱼ D^{tⱼ}(n){f} = D^{tⱼ}(n){∂²ₜⱼ f} − 2n D^{tⱼ}(n + 1){f}`. -/
theorem lemma_1_v {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsOpen Ω) {j : Fin d}
    (hj : ∀ t ∈ Ω, t j ≠ 0) {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) :
    EqOn (coordDeriv j (coordDeriv j ((derivInvCoord j)^[n] f)))
      (fun t => (derivInvCoord j)^[n] (coordDeriv j (coordDeriv j f)) t -
        2 * n * (derivInvCoord j)^[n + 1] f t) Ω := sorry

/-- **[PS11, Lemma 2, proof], p. 6**: for `g` smooth on `Ξ`,
`Δₓ(g Pₖ,ₗ) = (∂²ₓ₀ g + ∂²ᵣ g + (2k + m − 1) D_r(1){g}) Pₖ,ₗ` in `Ω`. -/
theorem lemma_2_proof_1 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (biLaplacianX (biRadialMul m g 0 0 0 P)) (biRadialMul m
      (coordDeriv 0 (coordDeriv 0 g) + coordDeriv 1 (coordDeriv 1 g) +
        (2 * k + m - 1 : ℝ) • invCoordDeriv 1 g) 0 0 0 P) (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 2, proof], p. 6**: for `g` smooth on `Ξ`,
`Δₓ(g ω Pₖ,ₗ) = (∂²ₓ₀ g + ∂²ᵣ g + (2k + m − 1) D^r(1){g}) ω Pₖ,ₗ` in `Ω`. -/
theorem lemma_2_proof_2 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (biLaplacianX (biRadialMul m 0 g 0 0 P)) (biRadialMul m 0
      (coordDeriv 0 (coordDeriv 0 g) + coordDeriv 1 (coordDeriv 1 g) +
        (2 * k + m - 1 : ℝ) • derivInvCoord 1 g) 0 0 P) (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 2, proof], p. 6**: for `g` smooth on `Ξ`,
`Δ_y(g Pₖ,ₗ) = (∂²_{y₀} g + ∂²_ρ g + (2l + m − 1) D_ρ(1){g}) Pₖ,ₗ` in `Ω`. -/
theorem lemma_2_proof_3 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 3)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (biLaplacianY (biRadialMul m g 0 0 0 P)) (biRadialMul m
      (coordDeriv 2 (coordDeriv 2 g) + coordDeriv 3 (coordDeriv 3 g) +
        (2 * l + m - 1 : ℝ) • invCoordDeriv 3 g) 0 0 0 P) (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 2, proof], p. 6**: for `g` smooth on `Ξ`,
`Δ_y(g Pₖ,ₗ ν) = (∂²_{y₀} g + ∂²_ρ g + (2l + m − 1) D^ρ(1){g}) Pₖ,ₗ ν` in `Ω`. -/
theorem lemma_2_proof_4 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 3)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ) :
    EqOn (biLaplacianY (biRadialMul m 0 0 g 0 P)) (biRadialMul m 0 0
      (coordDeriv 2 (coordDeriv 2 g) + coordDeriv 3 (coordDeriv 3 g) +
        (2 * l + m - 1 : ℝ) • derivInvCoord 3 g) 0 P) (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 2], p. 5, first formula**: for `h` smooth on `Ξ` with
`∂²ₓ₀h + ∂²ᵣh = ∂²_{y₀}h + ∂²_ρh = 0`, `Δₓⁿ(h Pₖ,ₗ) = ∏ⱼ₌₁ⁿ (2k + m − (2j − 1)) D_r(n){h} Pₖ,ₗ`. -/
theorem lemma_2_i {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {h : (Fin 4 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ)
    (hx : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 h) t + coordDeriv 1 (coordDeriv 1 h) t = 0)
    (_hy : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 h) t + coordDeriv 3 (coordDeriv 3 h) t = 0)
    (n : ℕ) :
    EqOn (biLaplacianX^[n] (biRadialMul m h 0 0 0 P))
      (biRadialMul m (lemmaTwoCoeff (2 * k + m - 1) n • (invCoordDeriv 1)^[n] h) 0 0 0 P)
      (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 2], p. 5, second formula**:
`Δₓⁿ(h ω Pₖ,ₗ) = ∏ⱼ₌₁ⁿ (2k + m − (2j − 1)) D^r(n){h} ω Pₖ,ₗ`. -/
theorem lemma_2_ii {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {h : (Fin 4 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ)
    (hx : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 h) t + coordDeriv 1 (coordDeriv 1 h) t = 0)
    (_hy : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 h) t + coordDeriv 3 (coordDeriv 3 h) t = 0)
    (n : ℕ) :
    EqOn (biLaplacianX^[n] (biRadialMul m 0 h 0 0 P))
      (biRadialMul m 0 (lemmaTwoCoeff (2 * k + m - 1) n • (derivInvCoord 1)^[n] h) 0 0 P)
      (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 2], p. 5, third formula**:
`Δ_yⁿ(h Pₖ,ₗ) = ∏ⱼ₌₁ⁿ (2l + m − (2j − 1)) D_ρ(n){h} Pₖ,ₗ`. -/
theorem lemma_2_iii {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 3)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {h : (Fin 4 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ)
    (_hx : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 h) t + coordDeriv 1 (coordDeriv 1 h) t = 0)
    (hy : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 h) t + coordDeriv 3 (coordDeriv 3 h) t = 0)
    (n : ℕ) :
    EqOn (biLaplacianY^[n] (biRadialMul m h 0 0 0 P))
      (biRadialMul m (lemmaTwoCoeff (2 * l + m - 1) n • (invCoordDeriv 3)^[n] h) 0 0 0 P)
      (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 2], p. 6, fourth formula**:
`Δ_yⁿ(h Pₖ,ₗ ν) = ∏ⱼ₌₁ⁿ (2l + m − (2j − 1)) D^ρ(n){h} Pₖ,ₗ ν`. -/
theorem lemma_2_iv {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 3)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {h : (Fin 4 → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h Ξ)
    (_hx : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 0 h) t + coordDeriv 1 (coordDeriv 1 h) t = 0)
    (hy : ∀ t ∈ Ξ, coordDeriv 2 (coordDeriv 2 h) t + coordDeriv 3 (coordDeriv 3 h) t = 0)
    (n : ℕ) :
    EqOn (biLaplacianY^[n] (biRadialMul m 0 0 h 0 P))
      (biRadialMul m 0 0 (lemmaTwoCoeff (2 * l + m - 1) n • (derivInvCoord 3)^[n] h) 0 P)
      (biRadialDomain m Ξ) := sorry

/-- **[PS11, Lemma 3], p. 7**: if `A, B, C, D` satisfy the Vekua-type systems
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`, `∂ₓ₀C − ∂ᵣD = ((2k + m − 1)/r) D`,
`∂ₓ₀D + ∂ᵣC = 0`, `∂_{y₀}A − ∂_ρC = ((2l + m − 1)/ρ) C`, `∂_{y₀}C + ∂_ρA = 0`,
`∂_{y₀}B − ∂_ρD = ((2l + m − 1)/ρ) D`, `∂_{y₀}D + ∂_ρB = 0`, then
`F = A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν` is biregular. -/
theorem lemma_3 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1 ∧ 0 < t 3)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + m - 1) / t 1 * B t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    (e₃ : ∀ t ∈ Ξ, coordDeriv 0 C t - coordDeriv 1 D t = (2 * k + m - 1) / t 1 * D t)
    (e₄ : ∀ t ∈ Ξ, coordDeriv 0 D t + coordDeriv 1 C t = 0)
    (e₅ : ∀ t ∈ Ξ, coordDeriv 2 A t - coordDeriv 3 C t = (2 * l + m - 1) / t 3 * C t)
    (e₆ : ∀ t ∈ Ξ, coordDeriv 2 C t + coordDeriv 3 A t = 0)
    (e₇ : ∀ t ∈ Ξ, coordDeriv 2 B t - coordDeriv 3 D t = (2 * l + m - 1) / t 3 * D t)
    (e₈ : ∀ t ∈ Ξ, coordDeriv 2 D t + coordDeriv 3 B t = 0) :
    IsCKBiregular {p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) |
        (ckPointEquiv m p.1, ckPointEquiv m p.2) ∈ biRadialDomain m Ξ}
      (fun p => biRadialMul m A B C D P (ckPointEquiv m p.1, ckPointEquiv m p.2)) := sorry

/-- **[PS11, Lemma 3, proof], p. 8**: `∂ₓ⃗F = ∂ᵣA ω Pₖ,ₗ − (∂ᵣB + ((2k + m − 1)/r) B) Pₖ,ₗ
+ ∂ᵣC ω Pₖ,ₗ ν − (∂ᵣD + ((2k + m − 1)/r) D) Pₖ,ₗ ν`. -/
theorem lemma_3_proof_1 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    {x y : ℝ × EuclideanPoint m} (hp : (x, y) ∈ biRadialDomain m Ξ) :
    smoothCKSpatialDirac (fun x => biRadialMul m A B C D P (x, y)) x = biRadialMul m
      (fun t => -(coordDeriv 1 B t + (2 * k + m - 1) / t 1 * B t)) (coordDeriv 1 A)
      (fun t => -(coordDeriv 1 D t + (2 * k + m - 1) / t 1 * D t)) (coordDeriv 1 C) P (x, y) := sorry

/-- **[PS11, Lemma 3, proof], p. 8**: `∂ₓF = (∂ₓ₀A − ∂ᵣB − ((2k + m − 1)/r) B) Pₖ,ₗ
+ (∂ₓ₀B + ∂ᵣA) ω Pₖ,ₗ + (∂ₓ₀C − ∂ᵣD − ((2k + m − 1)/r) D) Pₖ,ₗ ν + (∂ₓ₀D + ∂ᵣC) ω Pₖ,ₗ ν`. -/
theorem lemma_3_proof_2 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    {x y : ℝ × EuclideanPoint m} (hp : (x, y) ∈ biRadialDomain m Ξ) :
    smoothCKDirac (fun x => biRadialMul m A B C D P (x, y)) x = biRadialMul m
      (fun t => coordDeriv 0 A t - coordDeriv 1 B t - (2 * k + m - 1) / t 1 * B t)
      (fun t => coordDeriv 0 B t + coordDeriv 1 A t)
      (fun t => coordDeriv 0 C t - coordDeriv 1 D t - (2 * k + m - 1) / t 1 * D t)
      (fun t => coordDeriv 0 D t + coordDeriv 1 C t) P (x, y) := sorry

/-- **[PS11, Lemma 3, proof], p. 8**: `F∂_y = (∂_{y₀}A − ∂_ρC − ((2l + m − 1)/ρ) C) Pₖ,ₗ
+ (∂_{y₀}B − ∂_ρD − ((2l + m − 1)/ρ) D) ω Pₖ,ₗ + (∂_{y₀}C + ∂_ρA) Pₖ,ₗ ν
+ (∂_{y₀}D + ∂_ρB) ω Pₖ,ₗ ν`. -/
theorem lemma_3_proof_3 {m k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 3)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) {A B C D : (Fin 4 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    {x y : ℝ × EuclideanPoint m} (hp : (x, y) ∈ biRadialDomain m Ξ) :
    smoothCKRightDirac (fun y => biRadialMul m A B C D P (x, y)) y = biRadialMul m
      (fun t => coordDeriv 2 A t - coordDeriv 3 C t - (2 * l + m - 1) / t 3 * C t)
      (fun t => coordDeriv 2 B t - coordDeriv 3 D t - (2 * l + m - 1) / t 3 * D t)
      (fun t => coordDeriv 2 C t + coordDeriv 3 A t)
      (fun t => coordDeriv 2 D t + coordDeriv 3 B t) P (x, y) := sorry

/-- **[PS11, §3, Remark], p. 9**: for `u + iv` holomorphic in an open `U ⊆ ℂ²`, `u₁ = u`,
`v₁ = u₂ = v`, `v₂ = −u` satisfy the Cauchy–Riemann systems of §3:
`∂ₓ₁u₁ = ∂_{y₁}v₁`, `∂_{y₁}u₁ = −∂ₓ₁v₁`, `∂ₓ₁u₂ = ∂_{y₁}v₂`, `∂_{y₁}u₂ = −∂ₓ₁v₂`,
`∂ₓ₂u₁ = ∂_{y₂}u₂`, `∂_{y₂}u₁ = −∂ₓ₂u₂`, `∂ₓ₂v₁ = ∂_{y₂}v₂`, `∂_{y₂}v₁ = −∂ₓ₂v₂`. -/
theorem remark {U : Set (ℂ × ℂ)} (hU : IsOpen U) {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    BiCauchyRiemannOn (biplaneToC ⁻¹' U) (fun t => (f (biplaneToC t)).re)
      (fun t => (f (biplaneToC t)).im) (fun t => (f (biplaneToC t)).im)
      (fun t => -(f (biplaneToC t)).re) := sorry

/-- **[PS11, Theorem 2], p. 9**: for odd `m`, `uⱼ`, `vⱼ` on `Ξ ⊆ ℝ²₊ × ℝ²₊` with `u₁ + iv₁`,
`u₂ + iv₂` holomorphic in `z₁ = x₁ + iy₁` and `u₁ + iu₂`, `v₁ + iv₂` holomorphic in
`z₂ = x₂ + iy₂`, `Δₓ^{k+(m−1)/2} Δ_y^{l+(m−1)/2} (u₁ Pₖ,ₗ + v₁ ω Pₖ,ₗ + u₂ Pₖ,ₗ ν + v₂ ω Pₖ,ₗ ν)` is
biregular in `Ω = {(x, y) : (x₀, r, y₀, ρ) ∈ Ξ}`. -/
theorem theorem_2 {m : ℕ} (hm : Odd m) {k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1 ∧ 0 < t 3) {u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ Ξ) (hv₁ : ContDiffOn ℝ 1 v₁ Ξ) (hu₂ : ContDiffOn ℝ 1 u₂ Ξ)
    (hv₂ : ContDiffOn ℝ 1 v₂ Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 u₁ t = coordDeriv 1 v₁ t)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 1 u₁ t = -coordDeriv 0 v₁ t)
    (h₃ : ∀ t ∈ Ξ, coordDeriv 0 u₂ t = coordDeriv 1 v₂ t)
    (h₄ : ∀ t ∈ Ξ, coordDeriv 1 u₂ t = -coordDeriv 0 v₂ t)
    (h₅ : ∀ t ∈ Ξ, coordDeriv 2 u₁ t = coordDeriv 3 u₂ t)
    (h₆ : ∀ t ∈ Ξ, coordDeriv 3 u₁ t = -coordDeriv 2 u₂ t)
    (h₇ : ∀ t ∈ Ξ, coordDeriv 2 v₁ t = coordDeriv 3 v₂ t)
    (h₈ : ∀ t ∈ Ξ, coordDeriv 3 v₁ t = -coordDeriv 2 v₂ t)
    {P : EuclideanPoint m × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousBiregular k l P) :
    IsCKBiregular {p : EuclideanPoint (m + 1) × EuclideanPoint (m + 1) |
        (ckPointEquiv m p.1, ckPointEquiv m p.2) ∈ biRadialDomain m Ξ}
      (fun p => (biLaplacianX^[k + (m - 1) / 2] (biLaplacianY^[l + (m - 1) / 2]
        (biRadialMul m u₁ v₁ u₂ v₂ P))) (ckPointEquiv m p.1, ckPointEquiv m p.2)) := sorry

/-- **[PS11, Theorem 2, proof], p. 9**: for `m = 2M + 1`,
`Δₓ^{k+M} Δ_y^{l+M} (u₁ Pₖ,ₗ + v₁ ω Pₖ,ₗ + u₂ Pₖ,ₗ ν + v₂ ω Pₖ,ₗ ν)
= (2k + m − 1)!! (2l + m − 1)!! (A Pₖ,ₗ + B ω Pₖ,ₗ + C Pₖ,ₗ ν + D ω Pₖ,ₗ ν)` with
`A = D_r(k + M) D_ρ(l + M){u₁}`, `B = D^r(k + M) D_ρ(l + M){v₁}`, `C = D_r(k + M) D^ρ(l + M){u₂}`,
`D = D^r(k + M) D^ρ(l + M){v₂}`. -/
theorem theorem_2_closed_form {M k l : ℕ} {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞpos : ∀ t ∈ Ξ, 0 < t 1 ∧ 0 < t 3) {u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ Ξ) (hv₁ : ContDiffOn ℝ 1 v₁ Ξ) (hu₂ : ContDiffOn ℝ 1 u₂ Ξ)
    (hv₂ : ContDiffOn ℝ 1 v₂ Ξ) (h : BiCauchyRiemannOn Ξ u₁ v₁ u₂ v₂)
    {P : EuclideanPoint (2 * M + 1) × EuclideanPoint (2 * M + 1) →
      EuclideanCliffordAlgebra (2 * M + 1)} (hP : IsHomogeneousBiregular k l P) :
    EqOn (biLaplacianX^[k + M] (biLaplacianY^[l + M] (biRadialMul (2 * M + 1) u₁ v₁ u₂ v₂ P)))
      (fun p => (lemmaTwoCoeff (2 * (k + M : ℕ)) (k + M) *
          lemmaTwoCoeff (2 * (l + M : ℕ)) (l + M)) •
        biRadialMul (2 * M + 1) ((invCoordDeriv 1)^[k + M] ((invCoordDeriv 3)^[l + M] u₁))
          ((derivInvCoord 1)^[k + M] ((invCoordDeriv 3)^[l + M] v₁))
          ((invCoordDeriv 1)^[k + M] ((derivInvCoord 3)^[l + M] u₂))
          ((derivInvCoord 1)^[k + M] ((derivInvCoord 3)^[l + M] v₂)) P p)
      (biRadialDomain (2 * M + 1) Ξ) := sorry

/-- **[PS11, Theorem 2, proof], pp. 9–10**: `A`, `B`, `C`, `D` satisfy the Vekua-type systems of
Lemma 3, with `2K = 2k + m − 1`, `2L = 2l + m − 1`: `∂ₓ₀A − ∂ᵣB = (2K/r) B`, `∂ₓ₀B + ∂ᵣA = 0`,
`∂ₓ₀C − ∂ᵣD = (2K/r) D`, `∂ₓ₀D + ∂ᵣC = 0`, `∂_{y₀}A − ∂_ρC = (2L/ρ) C`, `∂_{y₀}C + ∂_ρA = 0`,
`∂_{y₀}B − ∂_ρD = (2L/ρ) D`, `∂_{y₀}D + ∂_ρB = 0`. -/
theorem theorem_2_vekua {Ξ : Set (Fin 4 → ℝ)} (hΞ : IsOpen Ξ) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0)
    (h₃ : ∀ t ∈ Ξ, t 3 ≠ 0) {u₁ v₁ u₂ v₂ : (Fin 4 → ℝ) → ℝ} (hu₁ : ContDiffOn ℝ 1 u₁ Ξ)
    (hv₁ : ContDiffOn ℝ 1 v₁ Ξ) (hu₂ : ContDiffOn ℝ 1 u₂ Ξ) (hv₂ : ContDiffOn ℝ 1 v₂ Ξ)
    (h : BiCauchyRiemannOn Ξ u₁ v₁ u₂ v₂) (K L : ℕ) :
    (∀ t ∈ Ξ, coordDeriv 0 ((invCoordDeriv 1)^[K] ((invCoordDeriv 3)^[L] u₁)) t -
        coordDeriv 1 ((derivInvCoord 1)^[K] ((invCoordDeriv 3)^[L] v₁)) t =
          2 * K / t 1 * (derivInvCoord 1)^[K] ((invCoordDeriv 3)^[L] v₁) t) ∧
    (∀ t ∈ Ξ, coordDeriv 0 ((derivInvCoord 1)^[K] ((invCoordDeriv 3)^[L] v₁)) t +
        coordDeriv 1 ((invCoordDeriv 1)^[K] ((invCoordDeriv 3)^[L] u₁)) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 0 ((invCoordDeriv 1)^[K] ((derivInvCoord 3)^[L] u₂)) t -
        coordDeriv 1 ((derivInvCoord 1)^[K] ((derivInvCoord 3)^[L] v₂)) t =
          2 * K / t 1 * (derivInvCoord 1)^[K] ((derivInvCoord 3)^[L] v₂) t) ∧
    (∀ t ∈ Ξ, coordDeriv 0 ((derivInvCoord 1)^[K] ((derivInvCoord 3)^[L] v₂)) t +
        coordDeriv 1 ((invCoordDeriv 1)^[K] ((derivInvCoord 3)^[L] u₂)) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 2 ((invCoordDeriv 1)^[K] ((invCoordDeriv 3)^[L] u₁)) t -
        coordDeriv 3 ((invCoordDeriv 1)^[K] ((derivInvCoord 3)^[L] u₂)) t =
          2 * L / t 3 * (invCoordDeriv 1)^[K] ((derivInvCoord 3)^[L] u₂) t) ∧
    (∀ t ∈ Ξ, coordDeriv 2 ((invCoordDeriv 1)^[K] ((derivInvCoord 3)^[L] u₂)) t +
        coordDeriv 3 ((invCoordDeriv 1)^[K] ((invCoordDeriv 3)^[L] u₁)) t = 0) ∧
    (∀ t ∈ Ξ, coordDeriv 2 ((derivInvCoord 1)^[K] ((invCoordDeriv 3)^[L] v₁)) t -
        coordDeriv 3 ((derivInvCoord 1)^[K] ((derivInvCoord 3)^[L] v₂)) t =
          2 * L / t 3 * (derivInvCoord 1)^[K] ((derivInvCoord 3)^[L] v₂) t) ∧
    (∀ t ∈ Ξ, coordDeriv 2 ((derivInvCoord 1)^[K] ((derivInvCoord 3)^[L] v₂)) t +
        coordDeriv 3 ((derivInvCoord 1)^[K] ((invCoordDeriv 3)^[L] v₁)) t = 0) := sorry

end CliffordAnalysis.Comparator.PS11
