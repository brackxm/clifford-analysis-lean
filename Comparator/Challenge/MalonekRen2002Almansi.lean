/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.AlmansiFormulas
public import CliffordAnalysis.Polynomial.Almansi

/-!
# The comparator challenge: [MR02]

Generated from `CliffordAnalysis/Literature/MalonekRen2002Almansi.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.MR02

/-- **[MR02, Almansi's theorem, p. 1542; (7), p. 1545]**: on a domain `Ω` star-like with centre `0`,
`n ≥ 1`, a smooth `f` is polyharmonic of degree `m`, `Δᵐ f = 0`, iff `f = ∑_{i<m} (−|x|²)ⁱ uᵢ` with
every `uᵢ` harmonic. -/
theorem almansi_theorem {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (m : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) :
    (∀ y ∈ Ω, (smoothLaplacian^[m] f) y = 0) ↔
      ∃ u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ i < m, CliffordSmoothOn (u i) Ω ∧ ∀ y ∈ Ω, smoothLaplacian (u i) y = 0) ∧
        ∀ y ∈ Ω, f y = almansiSum m u y := sorry

/-- **[MR02, Almansi's theorem, p. 1542; (7), p. 1545]**, uniqueness: a vanishing
`∑_{i<m} (−|x|²)ⁱ uᵢ` with harmonic `uᵢ` has every `uᵢ = 0`. -/
theorem almansi_theorem_unique {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (m : ℕ) {u : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : ∀ i < m, CliffordSmoothOn (u i) Ω ∧ ∀ y ∈ Ω, smoothLaplacian (u i) y = 0)
    (h0 : ∀ y ∈ Ω, almansiSum m u y = 0) : ∀ i < m, ∀ y ∈ Ω, u i y = 0 := sorry

/-- **[MR02, (6)], p. 1545**: on a domain `Ω` star-like with centre `0`, `n ≥ 1`, `G₁ = H₂ = H₁ ⊕ xH₁`:
a smooth `f` is harmonic iff `f = g + xh` with `g`, `h` monogenic (the sum direct by the case `k = 2`
of `theorem_2_1_unique`). -/
theorem equation_6 {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) :
    (∀ y ∈ Ω, smoothLaplacian f y = 0) ↔
      ∃ g h : EuclideanPoint n → EuclideanCliffordAlgebra n,
        (CliffordSmoothOn g Ω ∧ ∀ y ∈ Ω, smoothDirac g y = 0) ∧
        (CliffordSmoothOn h Ω ∧ ∀ y ∈ Ω, smoothDirac h y = 0) ∧
        ∀ y ∈ Ω, f y = g y + posPow 1 h y := sorry

/-- **[MR02, (8)], p. 1545**: for `n ≥ 1`, `P_k = H(k) ⊕ xH(k − 1) ⊕ ⋯ ⊕ xᵏH(0)`, the pieces
independent and spanning. -/
theorem equation_8 {n : ℕ} (hn : 0 < n) (k : ℕ) :
    iSupIndep (positionMonogenicPiece n k) ∧
      ⨆ s, positionMonogenicPiece n k s = (homogeneousCliffordSubmodule n k).restrictScalars ℝ := sorry

/-- **[MR02, (9)–(10)], p. 1545**: for `n ≥ 1` and `f` harmonic in the unit ball `B`,
`g = (I + ½ x I_{n/2} D) f` and `h = −½ I_{n/2} D f` are monogenic in `B` and `f = g + xh`. -/
theorem equation_9_10 {n : ℕ} (hn : 0 < n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f {y | euclideanNormSq y < 1})
    (hΔ : ∀ y ∈ {y : EuclideanPoint n | euclideanNormSq y < 1}, smoothLaplacian f y = 0) :
    SmoothMonogenicOnNhd
        (fun y => f y + (1 / 2 : ℝ) • posPow 1 (rayIntegral (n - 1) (smoothDirac f)) y)
        {y | euclideanNormSq y < 1} ∧
      SmoothMonogenicOnNhd (fun y => (-1 / 2 : ℝ) • rayIntegral (n - 1) (smoothDirac f) y)
        {y | euclideanNormSq y < 1} ∧
      ∀ y ∈ {y : EuclideanPoint n | euclideanNormSq y < 1},
        f y = (f y + (1 / 2 : ℝ) • posPow 1 (rayIntegral (n - 1) (smoothDirac f)) y) +
          posPow 1 (fun z => (-1 / 2 : ℝ) • rayIntegral (n - 1) (smoothDirac f) z) y := sorry

/-- **[MR02, p. 1546]**: for `h ∈ H(k − 1)`, `k ≥ 1`, `p(x) = |x|^{−n−2(k−1)} x h(x)` is monogenic
in `ℝⁿ ∖ {0}` and homogeneous of degree `−n − k + 2`, `p(λx) = λ^{−n−k+2} p(x)`; corrected to
`λ > 0`, the paper's `λ ∈ ℝ` failing for `λ < 0` when `n` is odd (`page_1546_printed`). -/
theorem outer_monogenic {n k : ℕ} (hk : 1 ≤ k) {h : CliffordPolynomial n}
    (hh : h ∈ homogeneousMonogenicSubmodule n (k - 1)) :
    SmoothMonogenicOnNhd
        (fun y => euclideanNormSq y ^ ((-(n : ℝ) - 2 * ((k : ℝ) - 1)) / 2) •
          posPow 1 (cliffordPolynomialRealize n h) y) {y | y ≠ 0} ∧
      ∀ (t : ℝ), 0 < t → ∀ y : EuclideanPoint n, y ≠ 0 →
        euclideanNormSq (t • y) ^ ((-(n : ℝ) - 2 * ((k : ℝ) - 1)) / 2) •
            posPow 1 (cliffordPolynomialRealize n h) (t • y) =
          t ^ (2 - (n : ℝ) - k) • (euclideanNormSq y ^ ((-(n : ℝ) - 2 * ((k : ℝ) - 1)) / 2) •
            posPow 1 (cliffordPolynomialRealize n h) y) := sorry

/-- **[MR02, Theorem 2.1], p. 1544**: on a domain `Ω` star-like with centre `0`, `n ≥ 1`, a smooth
`f` is polymonogenic of degree `k`, `D^k f = 0`, iff `f = f₁ + x f₂ + ⋯ + x^{k−1} f_k` with every
`f_j` monogenic; the converse is the "if". -/
theorem theorem_2_1 {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (k : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) :
    (∀ y ∈ Ω, (smoothDirac^[k] f) y = 0) ↔
      ∃ g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ j < k, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0) ∧
        ∀ y ∈ Ω, f y = ∑ j ∈ Finset.range k, posPow j (g j) y := sorry

/-- **[MR02, Theorem 2.1], p. 1544**, uniqueness: a vanishing `∑_{j<k} xʲ g_j` with monogenic `g_j`
has every `g_j = 0`. -/
theorem theorem_2_1_unique {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (k : ℕ) {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j < k, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0)
    (h0 : ∀ y ∈ Ω, ∑ j ∈ Finset.range k, posPow j (g j) y = 0) :
    ∀ j < k, ∀ y ∈ Ω, g j y = 0 := sorry

/-- **[MR02, Theorem 2.1, (4)], p. 1544**: for `D^k f = 0` the parts given by the formulas (4),
`f_k = Q_{k−1} D^{k−1} f`, …, `f₁ = (I − xQ₁D) ⋯ (I − x^{k−1}Q_{k−1}D^{k−1}) f`, are monogenic with
`f = ∑_{j<k} xʲ f_{j+1}`. -/
theorem theorem_2_1_formulas {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (k : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) (hk : ∀ y ∈ Ω, (smoothDirac^[k] f) y = 0) :
    (∀ j < k, CliffordSmoothOn (almansiPart n k j f) Ω ∧
      ∀ y ∈ Ω, smoothDirac (almansiPart n k j f) y = 0) ∧
    ∀ y ∈ Ω, f y = ∑ j ∈ Finset.range k, posPow j (almansiPart n k j f) y := sorry

/-- **[MR02, Theorem 2.1, (4)], p. 1544**: any decomposition `f = ∑_{j<k} xʲ g_j` with monogenic
`g_j` is the one of the formulas (4). -/
theorem theorem_2_1_formulas_unique {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)}
    (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) (k : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j < k, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0)
    (hfg : ∀ y ∈ Ω, f y = ∑ j ∈ Finset.range k, posPow j (g j) y) :
    ∀ j < k, EqOn (g j) (almansiPart n k j f) Ω := sorry

/-- **[MR02, Lemma 3.1], p. 1546**, for `s = (p + 1)/2`: if `Ω ⊃ [0, x]` and `f ∈ C¹(Ω)`, then
`f(x) = I_s R_s f(x) = R_s I_s f(x)`. -/
theorem lemma_3_1 {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω) {x : EuclideanPoint n}
    (hx : segment ℝ 0 x ⊆ Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiffOn 1 f Ω) (p : ℕ) :
    rayIntegral p (fun y => (((p : ℝ) + 1) / 2) • f y + smoothEuler f y) x = f x ∧
      (((p : ℝ) + 1) / 2) • rayIntegral p f x + smoothEuler (rayIntegral p f) x = f x := sorry

/-- **[MR02, Lemma 3.2, (13)], p. 1547**, corrected: for `f ∈ C²(Ω)`, `DR_s f = R_{s+1} D f`; the
paper assumes `f ∈ C¹(Ω)`, for which `DR_s f` is not defined (README errata). -/
theorem lemma_3_2 {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 2 f Ω) (s : ℝ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    smoothDirac (fun y => s • f y + smoothEuler f y) x =
      (s + 1) • smoothDirac f x + smoothEuler (smoothDirac f) x := sorry

/-- **[MR02, (14)], p. 1547**, for `s = (p + 1)/2`: if `Ω ⊃ [0, x]` and `f ∈ C¹(Ω)`, then
`I_{s+1} D f(x) = D I_s f(x)`. -/
theorem equation_14 {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω) {x : EuclideanPoint n}
    (hx : segment ℝ 0 x ⊆ Ω) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiffOn 1 f Ω) (p : ℕ) :
    rayIntegral (p + 2) (smoothDirac f) x = smoothDirac (rayIntegral p f) x := sorry

/-- **[MR02, (15)], p. 1547**, the inclusion `Q_k H₁ ⊆ H₁`: on a domain `Ω` star-like with centre
`0`, `Q_k f` is monogenic for every `f` monogenic in `Ω`. -/
theorem equation_15 {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω)
    (k : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hfD : ∀ y ∈ Ω, smoothDirac f y = 0) : ∀ y ∈ Ω, smoothDirac (almansiQ n k f) y = 0 := sorry

/-- **[MR02, (15)], p. 1547**: on a domain `Ω` star-like with centre `0`, `n ≥ 1`, `Q_k H₁ = H₁`:
`Q_k` maps the monogenic functions in `Ω` onto themselves. -/
theorem equation_15_onto {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (k : ℕ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (hg : CliffordSmoothOn g Ω) (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) :
    ∃ f : EuclideanPoint n → EuclideanCliffordAlgebra n, CliffordSmoothOn f Ω ∧
      (∀ y ∈ Ω, smoothDirac f y = 0) ∧ EqOn (almansiQ n k f) g Ω := sorry

/-- **[MR02, Lemma 3.3], p. 1547**: `D^k x^k Q_k g = g` for `g` monogenic on a star-like `Ω`. -/
theorem lemma_3_3 {n : ℕ} (hn : 0 < n) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) (k : ℕ) {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmoothOn g Ω) (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) :
    ∀ y ∈ Ω, (smoothDirac^[k] (posPow k (almansiQ n k g))) y = g y := sorry

/-- **[MR02, (19)], p. 1548**: for `g` monogenic in `Ω`, `D(xg) = −2R_{n/2} g`. -/
theorem equation_19 {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothDirac (posPow 1 g) y = (-2 : ℝ) • (((n : ℝ) / 2) • g y + smoothEuler g y) := sorry

/-- **[MR02, (20)], p. 1548**: for `g` monogenic in `Ω` and `m ≥ 1`,
`D(x^{2m} g) = −2m x^{2m−1} g` and `D(x^{2m−1} g) = −2x^{2(m−1)} R_{n/2+m−1} g`. -/
theorem equation_20 {n m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω)
    (hgD : ∀ y ∈ Ω, smoothDirac g y = 0) {y : EuclideanPoint n} (hy : y ∈ Ω) :
    smoothDirac (posPow (2 * m) g) y = (-2 * (m : ℝ)) • posPow (2 * m - 1) g y ∧
      smoothDirac (posPow (2 * m - 1) g) y =
        (-2 : ℝ) • posPow (2 * (m - 1))
          (fun z => ((n : ℝ) / 2 + m - 1) • g z + smoothEuler g z) y := sorry

/-- **[MR02, Theorem 4.1], p. 1550**: on a domain `Ω ∌ 0`, `α ≠ 0`, a smooth `f` satisfies
`(|x|^{−α} x D)^k f = 0` iff `f = ∑_{j<k} |x|^{jα} g_j` with every `g_j` monogenic:
`U_k = H₁ ⊕ |x|^α H₁ ⊕ ⋯ ⊕ |x|^{(k−1)α} H₁`. -/
theorem theorem_4_1 {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0)
    {α : ℝ} (hα : α ≠ 0) (k : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) :
    EqOn ((weightedDirac α)^[k] f) 0 Ω ↔
      ∃ g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ j < k, SmoothMonogenicOnNhd (g j) Ω) ∧
        EqOn f (fun y => ∑ j ∈ Finset.range k, euclideanNormSq y ^ ((j : ℝ) * α / 2) • g j y) Ω := sorry

/-- **[MR02, Theorem 4.1], p. 1550**, the sum is direct: a vanishing `∑_{j<k} |x|^{jα} g_j` with
monogenic `g_j` has every `g_j = 0`. -/
theorem theorem_4_1_direct {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩ0 : ∀ x ∈ Ω, x ≠ 0) {α : ℝ} (hα : α ≠ 0) (k : ℕ)
    {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : ∀ j < k, SmoothMonogenicOnNhd (g j) Ω)
    (h : EqOn (fun y => ∑ j ∈ Finset.range k, euclideanNormSq y ^ ((j : ℝ) * α / 2) • g j y) 0 Ω) :
    ∀ j < k, EqOn (g j) 0 Ω := sorry

/-- **[MR02, Lemma 4.1], p. 1550**, corrected: for `f` monogenic on `Ω ∌ 0`,
`(|x|^{−α} x D)^k (|x|^{kα} f) = (−α)ᵏ k! f`. -/
theorem lemma_4_1 {n : ℕ} {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩ0 : ∀ x ∈ Ω, x ≠ 0)
    (hg : SmoothMonogenicOnNhd g Ω) (α : ℝ) (k : ℕ) :
    EqOn ((weightedDirac α)^[k] (fun y => euclideanNormSq y ^ ((k : ℝ) * α / 2) • g y))
      (fun y => ((-α) ^ k * k.factorial) • g y) Ω := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[MR02, p. 1546]**, as printed: `p(λx) = λ^{−n−k+2} p(x)` "for any `λ ∈ ℝ`" for the outer
spherical monogenic `p = |x|^{−n−2(k−1)} x h` fails at `λ = −1` for odd `n`: with `k = 1`, `h = 1`,
`p(−x) = −p(x)` while `(−1)^{−n−k+2} = 1`, at every `x ≠ 0`. -/
theorem page_1546_printed {n : ℕ} (hn : Odd n) {y : EuclideanPoint n} (hy : y ≠ 0) :
    outerExtension (((1 : ℕ) : ℝ) - 1) (fun _ => (1 : EuclideanCliffordAlgebra n)) ((-1 : ℝ) • y) ≠
      (-1 : ℝ) ^ (-(n : ℤ) - (1 : ℕ) + 2) •
        outerExtension (((1 : ℕ) : ℝ) - 1) (fun _ => (1 : EuclideanCliffordAlgebra n)) y := sorry

/-- **[MR02, (7)], p. 1545**, as printed: `G_m = G₁ ⊕ |x|² G₁ ⊕ ⋯ ⊕ |x|^{2(k−1)} G₁` with `k = 2m`,
as the line before it takes, fails already for polynomials, `n ≥ 1`: at `m = 1` it would make
`|x|²` harmonic. -/
theorem equation_7_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (m : ℕ) (p : MvPolynomial (Fin n) ℝ), scalarLaplacian^[m] p = 0 ↔
      ∃ h : ℕ → MvPolynomial (Fin n) ℝ, (∀ j, ScalarHarmonic (h j)) ∧
        p = ∑ j ∈ Finset.range (2 * m), scalarRadiusSq n ^ j * h j := sorry

/-- **[MR02, Lemma 4.1], p. 1550**, as printed: `C_k (|x|^{−α} x D)^k |x|^{kα} f = f` with
`C_k = (−α)ᵏ k!` fails at `k = 1`, `f = 1` on `ℝⁿ ∖ {0}`, `n ≥ 1`, for every `α` with `α² ≠ 1`. -/
theorem lemma_4_1_printed {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : α ^ 2 ≠ 1) :
    ¬ EqOn (fun y => ((-α) ^ 1 * (1 : ℕ).factorial) • (weightedDirac α)^[1]
        (fun y => euclideanNormSq y ^ (((1 : ℕ) : ℝ) * α / 2) • (1 : EuclideanCliffordAlgebra n)) y)
      (fun _ => (1 : EuclideanCliffordAlgebra n)) {x | x ≠ 0} := sorry

end CliffordAnalysis.Comparator.MR02
