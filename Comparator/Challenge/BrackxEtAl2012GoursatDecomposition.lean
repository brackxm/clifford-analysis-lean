/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.CK.CKGoursat
public import ClassicalAnalysis.PotentialTheory.PlanarGoursat
public import ClassicalAnalysis.Calculus.SimplyConnectedPrimitive

/-!
# The comparator challenge: [BDDeSS12]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2012GoursatDecomposition.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set InnerProductSpace Laplacian Complex ComplexConjugate ClassicalAnalysis

open scoped ContDiff

namespace CliffordAnalysis.Comparator.BDDeSS12

/-! ### §1: the introduction -/

/-- **[BDDeSS12, (1), p. 1]**, Goursat [10]: a real biharmonic `u` in a simply connected region
`Ω ⊆ ℂ` is `u = φ + φ̄ + z̄ψ + zψ̄ = 2 Re(φ + z̄ψ)` with `φ`, `ψ` holomorphic in `Ω`. -/
theorem introduction_1 {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ φ ψ : ℂ → ℂ, DifferentiableOn ℂ φ Ω ∧ DifferentiableOn ℂ ψ Ω ∧ ∀ z ∈ Ω,
      (u z : ℂ) = φ z + conj (φ z) + conj z * ψ z + z * conj (ψ z) ∧
        u z = 2 * (φ z + conj z * ψ z).re := sorry

/-- **[BDDeSS12, (2), p. 2]**: `u(x, y) = γ(x, y) + xα(x, y) + yβ(x, y)` with `γ = 2 Re φ`,
`α = 2 Re ψ`, `β = 2 Im ψ` harmonic in `Ω`, `α` and `β` conjugate harmonic. -/
theorem introduction_2 {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ γ α β : ℂ → ℝ, HarmonicOnNhd γ Ω ∧ HarmonicOnNhd α Ω ∧ HarmonicOnNhd β Ω ∧
      DifferentiableOn ℂ (fun z => (α z : ℂ) + I * β z) Ω ∧
      ∀ z ∈ Ω, u z = γ z + z.re * α z + z.im * β z := sorry

/-- **[BDDeSS12, (3), p. 2]** ([11], [9]): `u(x, y) = g₀(x, y) + (x² + y²)h₀(x, y)` with `g₀`, `h₀`
harmonic in `Ω`. -/
theorem introduction_3 {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ g₀ h₀ : ℂ → ℝ, HarmonicOnNhd g₀ Ω ∧ HarmonicOnNhd h₀ Ω ∧
      ∀ z ∈ Ω, u z = g₀ z + (z.re ^ 2 + z.im ^ 2) * h₀ z := sorry

/-- **[BDDeSS12, (4), p. 2]**: `u(x, y) = g₁(x, y) + xh₁(x, y)` with `g₁`, `h₁` harmonic in `Ω`. -/
theorem introduction_4 {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ g₁ h₁ : ℂ → ℝ, HarmonicOnNhd g₁ Ω ∧ HarmonicOnNhd h₁ Ω ∧ ∀ z ∈ Ω, u z = g₁ z + z.re * h₁ z := sorry

/-- **[BDDeSS12, (5), p. 2]**: `u(x, y) = g₂(x, y) + yh₂(x, y)` with `g₂`, `h₂` harmonic in `Ω`. -/
theorem introduction_5 {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ g₂ h₂ : ℂ → ℝ, HarmonicOnNhd g₂ Ω ∧ HarmonicOnNhd h₂ Ω ∧ ∀ z ∈ Ω, u z = g₂ z + z.im * h₂ z := sorry

/-- **[BDDeSS12, (6), p. 2]**, Almansi [1]: a real `U` with `ΔᵏU = 0` in a star domain `Ω ⊆ ℝ³`
(centred at the origin) is `U = h₀ + |x|²h₁ + ⋯ + |x|^{2(k−1)}h_{k−1}` with `hᵢ` harmonic in `Ω`. -/
theorem introduction_6 {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    (hstar : StarConvex ℝ 0 Ω) {k : ℕ} {U : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hU : PolyharmonicOn k U Ω) :
    ∃ h : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ, (∀ i < k, HarmonicOnNhd (h i) Ω) ∧
      ∀ x ∈ Ω, U x = ∑ i ∈ Finset.range k, (‖x‖ ^ 2) ^ i * h i x := sorry

/-! ### §2: the Euler operator -/

/-- **[BDDeSS12, (7), p. 4]**: `E_{m+1} = −Scal(x ∂ₓ) = ∑_{i=0}^m xᵢ∂_{xᵢ} = x₀∂_{x₀} + E_m`, on real
functions of `ℝ^{m+1}`. -/
theorem formula_7 {m : ℕ} (f : EuclideanPoint (m + 1) → ℝ) (x : EuclideanPoint (m + 1)) :
    -cliffordScalarCoord (m + 1) (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) x *
        smoothDirac (fun y => f y • (1 : EuclideanCliffordAlgebra (m + 1))) x) =
      ∑ i, x i * deriv (fun t => f (Function.update x i t)) (x i) ∧
    ∑ i, x i * deriv (fun t => f (Function.update x i t)) (x i) =
      x 0 * deriv (fun t => f (Function.update x 0 t)) (x 0) +
        ∑ j : Fin m, x j.succ * deriv (fun t => f (Function.update x j.succ t)) (x j.succ) := sorry

/-! ### §3: polyharmonic functions -/

/-- **[BDDeSS12, Proposition 1, p. 4]**: if `h⁽ᵖ⁾` is `(p)`-polyharmonic in `Ω`, then `x₀ʲh⁽ᵖ⁾` is
`(p + j)`-polyharmonic in `Ω`. -/
theorem proposition_1 {m : ℕ} (hm : 1 < m) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω) {p : ℕ} {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : PolyharmonicOn p h Ω)
    (j : ℕ) : PolyharmonicOn (p + j) (fun y => y 0 ^ j * h y) Ω := sorry

/-- **[BDDeSS12, Proposition 2, p. 5]**: if `h⁽ᵖ⁾` is `(p)`-polyharmonic in `Ω`, then `E_{m+1}h⁽ᵖ⁾`
also is `(p)`-polyharmonic in `Ω`. -/
theorem proposition_2 {m : ℕ} (hm : 1 < m) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω) {p : ℕ} {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : PolyharmonicOn p h Ω) :
    PolyharmonicOn p (fun y => fderiv ℝ h y y) Ω := sorry

/-- **[BDDeSS12, Proposition 3, p. 5]**: if `h⁽ᵖ⁾` is `(p)`-polyharmonic in `Ω`, then `ρ^{2k}h⁽ᵖ⁾`
also is `(p + k)`-polyharmonic in `Ω`, `ρ² = |x|²`. -/
theorem proposition_3 {m : ℕ} (hm : 1 < m) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω) {p : ℕ} {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : PolyharmonicOn p h Ω)
    (k : ℕ) : PolyharmonicOn (p + k) (fun y => (‖y‖ ^ 2) ^ k * h y) Ω := sorry

/-- **[BDDeSS12, Theorem 1, p. 6]** ([2]): if `h⁽ᵖ⁾` is `(p)`-polyharmonic in a star shaped region
`Ω` centred at the origin, there are unique `h₀, …, h_{p−1}`, each harmonic in `Ω`, with
`h⁽ᵖ⁾ = h₀ + ρ²h₁ + ρ⁴h₂ + ⋯ + ρ^{2p−2}h_{p−1}` in `Ω`. -/
theorem theorem_1 {m : ℕ} (hm : 1 < m) {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ : IsOpen Ω)
    (hstar : StarConvex ℝ 0 Ω) {p : ℕ} {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : PolyharmonicOn p h Ω) :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ, (∀ i < p, HarmonicOnNhd (v i) Ω) ∧
      (∀ y ∈ Ω, h y = ∑ i ∈ Finset.range p, (‖y‖ ^ 2) ^ i * v i y) ∧
      ∀ w : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ, (∀ i < p, HarmonicOnNhd (w i) Ω) →
        (∀ y ∈ Ω, h y = ∑ i ∈ Finset.range p, (‖y‖ ^ 2) ^ i * w i y) →
          ∀ i < p, ∀ y ∈ Ω, w i y = v i y := sorry

/-! ### §4: biharmonic functions -/

/-- **[BDDeSS12, Lemma 1, p. 6]**: given a real harmonic `h` on `ℝ^{m+1}`, there is a real harmonic
`h₀` on `ℝ^{m+1}` with `h = ∂_{x₀}h₀`. -/
theorem lemma_1 {m : ℕ} (hm : 1 < m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) :
    ∃ h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, HarmonicOnNhd h₀ univ ∧
      ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y := sorry

/-- **[BDDeSS12, (8), p. 6]**, corrected: for `h` harmonic on `ℝ^{m+1}`, `x₀*` and `α` smooth,
`h₀(x₀, x) = ∫_{x₀*}^{x₀} h(t, x) dt + α(x)` has
`Δh₀ = ∂_{x₀}h − ∫_{x₀*}^{x₀} ∂ₓ²h(t, x) dt − ∂ₓ²α`, `∂ₓ² = −Δₘ`. -/
theorem formula_8 {m : ℕ} (hm : 1 < m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) (x₀s : ℝ) {α : EuclideanSpace ℝ (Fin m) → ℝ} (hα : ContDiff ℝ ∞ α)
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
        α (spatialPartCLM m y)) y =
      fderiv ℝ h y (EuclideanSpace.single 0 1) +
        (∫ t in x₀s..y 0, Δ (fun x => h ((ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m x)))
          (spatialPartCLM m y)) + Δ α (spatialPartCLM m y) := sorry

/-- **[BDDeSS12, (9), p. 6]**: `h₀` is harmonic iff `Δₘα(x) = −∂_{x₀}h(x₀*, x)`. -/
theorem formula_9 {m : ℕ} (hm : 1 < m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) (x₀s : ℝ) {α : EuclideanSpace ℝ (Fin m) → ℝ} (hα : ContDiff ℝ ∞ α) :
    (∀ y, Δ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
        α (spatialPartCLM m y)) y = 0) ↔
      ∀ x, Δ α x = -fderiv ℝ h ((ckSpaceEquiv m).symm (x₀s, euclideanSpaceEquiv m x))
        (EuclideanSpace.single 0 1) := sorry

/-- **[BDDeSS12, Remark 1, p. 7]**: with the notations of Lemma 1, `H = h − e̅₀∂ₓh₀` is monogenic in
`ℝ^{m+1}`, `−e̅₀∂ₓh₀` is a conjugate harmonic function to `h` in the sense of [6], `H̄` is
anti-monogenic (`D̄H̄ = 0`), `D̄h₀ = H` and `Dh₀ = H̄`. -/
theorem remark_1 {m : ℕ} (hm : 1 < m) {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh₀ : HarmonicOnNhd h₀ univ) (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y)
    {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hH : ∀ p, H p = h ((ckSpaceEquiv m).symm p) • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) :
    SmoothCKMonogenicOnNhd H univ ∧
    (HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun p =>
        h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) ∘ ckSpaceEquiv m) univ ∧
      ∀ p, smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun p =>
          h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKSpatialDirac (fun p => h ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
            0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun p =>
          h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKTimeDerivative (fun p => h ((ckSpaceEquiv m).symm p) •
            (1 : EuclideanCliffordAlgebra m)) p = 0) ∧
    (ContDiff ℝ ∞ (ckCoordinates (fun p => cliffordConj (H p))) ∧
      ∀ p, smoothCKConjugateDirac (fun p => cliffordConj (H p)) p = 0) ∧
    smoothCKConjugateDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) = H ∧
    ∀ p, smoothCKDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p =
      cliffordConj (H p) := sorry

/-- **[BDDeSS12, Lemma 2, p. 7]**: given a real harmonic `h` in `ℝ^{m+1}`, there is a monogenic `H`
in `ℝ^{m+1}` with values in `ℝ ⊕ e̅₀ℝ^{(1)}_m` and `h = Scal(H) = Scal(H̄)`. -/
theorem lemma_2 {m : ℕ} (hm : 1 < m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) :
    ∃ H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd H univ ∧
      (∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H q) s = 0) ∧
      ∀ y, h y = cliffordScalarCoord m (H (ckSpaceEquiv m y)) ∧
        h y = cliffordScalarCoord m (cliffordConj (H (ckSpaceEquiv m y))) := sorry

/-- **[BDDeSS12, Lemma 3, p. 7]**: given a real harmonic `h` in `ℝ^{m+1}`, there are monogenic `G`,
`H` in `ℝ^{m+1}` with values in `ℝ ⊕ e̅₀ℝ^{(1)}_m`, `x₀h = ½ Scal[G + z̄H] = ½ Scal[Ḡ + zH̄]` and
`h = Scal(H) = Scal(H̄)`. -/
theorem lemma_3 {m : ℕ} (hm : 1 < m) {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : HarmonicOnNhd h univ) :
    ∃ G H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      (SmoothCKMonogenicOnNhd G univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (G q) s = 0) ∧
      (SmoothCKMonogenicOnNhd H univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H q) s = 0) ∧
      ∀ y, y 0 * h y = 1 / 2 * cliffordScalarCoord m (G (ckSpaceEquiv m y) +
          ckParavectorConj (ckSpaceEquiv m y) * H (ckSpaceEquiv m y)) ∧
        y 0 * h y = 1 / 2 * cliffordScalarCoord m (cliffordConj (G (ckSpaceEquiv m y)) +
          ckParavector (ckSpaceEquiv m y) * cliffordConj (H (ckSpaceEquiv m y))) ∧
        h y = cliffordScalarCoord m (H (ckSpaceEquiv m y)) ∧
        h y = cliffordScalarCoord m (cliffordConj (H (ckSpaceEquiv m y))) := sorry

/-- **[BDDeSS12, Lemma 4, p. 8]**: given a real biharmonic `h⁽²⁾` in `ℝ^{m+1}`, there are real
harmonic `g`, `h` in `ℝ^{m+1}` with `h⁽²⁾ = g + x₀h`. -/
theorem lemma_4 {m : ℕ} (hm : 1 < m) {h₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : PolyharmonicOn 2 h₂ univ) :
    ∃ g h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, HarmonicOnNhd g univ ∧ HarmonicOnNhd h univ ∧
      ∀ y, h₂ y = g y + y 0 * h y := sorry

/-- **[BDDeSS12, Lemma 5, p. 8]**, Goursat for biharmonic functions: given a real biharmonic `h⁽²⁾`,
there are monogenic `G`, `H` in `ℝ^{m+1}` with values in `ℝ ⊕ e̅₀ℝ^{(1)}_m` and
`h⁽²⁾ = Scal[G + z̄H] = Scal[Ḡ + zH̄]`. -/
theorem lemma_5 {m : ℕ} (hm : 1 < m) {h₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : PolyharmonicOn 2 h₂ univ) :
    ∃ G H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      (SmoothCKMonogenicOnNhd G univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (G q) s = 0) ∧
      (SmoothCKMonogenicOnNhd H univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H q) s = 0) ∧
      ∀ y, h₂ y = cliffordScalarCoord m (G (ckSpaceEquiv m y) +
          ckParavectorConj (ckSpaceEquiv m y) * H (ckSpaceEquiv m y)) ∧
        h₂ y = cliffordScalarCoord m (cliffordConj (G (ckSpaceEquiv m y)) +
          ckParavector (ckSpaceEquiv m y) * cliffordConj (H (ckSpaceEquiv m y))) := sorry

/-! ### §5: polyharmonic functions -/

/-- **[BDDeSS12, Lemma 6, p. 9]**: given a real `(p)`-polyharmonic `h⁽ᵖ⁾` in `ℝ^{m+1}`, there are real
harmonic `g, h₁, …, h_{p−1}` in `ℝ^{m+1}` with `h⁽ᵖ⁾ = g + x₀h₁ + x₀²h₂ + ⋯ + x₀^{p−1}h_{p−1}`. -/
theorem lemma_6 {m : ℕ} (hm : 1 < m) {p : ℕ} {hp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : PolyharmonicOn p hp univ) :
    ∃ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (h : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
      HarmonicOnNhd g univ ∧ (∀ i, HarmonicOnNhd (h i) univ) ∧
        ∀ y, hp y = g y + ∑ k ∈ Finset.Ico 1 p, y 0 ^ k * h k y := sorry

/-- **[BDDeSS12, Lemma 7, p. 10]**: for each `j ∈ ℕ`, for the monogenic `H = h − e̅₀∂ₓh₀` of Lemma 2,
`Scal[zʲH̄] = Scal[z̄ʲH] = 2ʲx₀ʲh + g⁽ʲ⁾` with `h = Scal[H] = Scal[H̄]` and `g⁽ʲ⁾` a real
`(j)`-polyharmonic function in `ℝ^{m+1}`. -/
theorem lemma_7 {m : ℕ} (hm : 1 < m) {h h₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh₀ : HarmonicOnNhd h₀ univ) (hh : ∀ y, fderiv ℝ h₀ y (EuclideanSpace.single 0 1) = h y)
    {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hH : ∀ p, H p = h ((ckSpaceEquiv m).symm p) • 1 -
      smoothCKSpatialDirac (fun p => h₀ ((ckSpaceEquiv m).symm p) • (1 : EuclideanCliffordAlgebra m)) p)
    (j : ℕ) :
    ∃ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, PolyharmonicOn j g univ ∧ ∀ y,
      cliffordScalarCoord m (ckParavector (ckSpaceEquiv m y) ^ j * cliffordConj (H (ckSpaceEquiv m y))) =
          cliffordScalarCoord m (ckParavectorConj (ckSpaceEquiv m y) ^ j * H (ckSpaceEquiv m y)) ∧
        cliffordScalarCoord m (ckParavectorConj (ckSpaceEquiv m y) ^ j * H (ckSpaceEquiv m y)) =
          2 ^ j * y 0 ^ j * h y + g y := sorry

/-- **[BDDeSS12, Proposition 4, p. 11]**, Goursat for polyharmonic functions: given a real
`(p)`-polyharmonic `h⁽ᵖ⁾` in `ℝ^{m+1}`, there are monogenic `H₀, H₁, …, H_{p−1}` in `ℝ^{m+1}` with
values in `ℝ ⊕ e̅₀ℝ^{(1)}_m` and `h⁽ᵖ⁾ = Scal[H₀ + z̄H₁ + z̄²H₂ + ⋯ + z̄^{p−1}H_{p−1}]
= Scal[H̄₀ + zH̄₁ + z²H̄₂ + ⋯ + z^{p−1}H̄_{p−1}]`. -/
theorem proposition_4 {m : ℕ} (hm : 1 < m) {p : ℕ} {hp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hh : PolyharmonicOn p hp univ) :
    ∃ H : ℕ → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ i, SmoothCKMonogenicOnNhd (H i) univ ∧
        ∀ q (s : Finset (Fin m)), 1 < s.card → euclideanCliffordCoordinateEquiv m (H i q) s = 0) ∧
      ∀ y, hp y = cliffordScalarCoord m (∑ i ∈ Finset.range p,
          ckParavectorConj (ckSpaceEquiv m y) ^ i * H i (ckSpaceEquiv m y)) ∧
        hp y = cliffordScalarCoord m (∑ i ∈ Finset.range p,
          ckParavector (ckSpaceEquiv m y) ^ i * cliffordConj (H i (ckSpaceEquiv m y))) := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDDeSS12, (8), p. 6]**, as printed: `Δh₀ = ∂_{x₀}h₀ − ∫_{x₀*}^{x₀} ∂ₓ²h(t, x) dt − ∂ₓ²α` fails:
for `h = x₀`, `x₀* = 0`, `α = 0` it reads `1 = 0` at the origin; the printed `∂_{x₀}h₀` stands for
`∂_{x₀}h`. -/
theorem formula_8_printed {m : ℕ} (hm : 1 < m) :
    ¬ ∀ (h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), HarmonicOnNhd h univ → ∀ (x₀s : ℝ)
      (α : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ ∞ α → ∀ y,
        Δ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
            α (spatialPartCLM m y)) y =
          fderiv ℝ (fun y => (∫ t in x₀s..y 0, h ((ckSpaceEquiv m).symm (t, (ckSpaceEquiv m y).2))) +
              α (spatialPartCLM m y)) y (EuclideanSpace.single 0 1) +
            (∫ t in x₀s..y 0, Δ (fun x => h ((ckSpaceEquiv m).symm (t, euclideanSpaceEquiv m x)))
              (spatialPartCLM m y)) + Δ α (spatialPartCLM m y) := sorry

end CliffordAnalysis.Comparator.BDDeSS12
