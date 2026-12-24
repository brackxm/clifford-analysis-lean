/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.UniqueInverses
public import CliffordAnalysis.Polynomial.PolymonogenicFischer
public import CliffordAnalysis.Harmonic.PolymonogenicRegularity
public import CliffordAnalysis.Polynomial.ExplicitMonogenicDecomposition

/-!
# The comparator challenge: [BCRS89]

Generated from `CliffordAnalysis/Literature/BrackxEtAl1989HarmonicMonogenicDecomposition.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MvPolynomial

open ClassicalAnalysis

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BCRS89

open ClassicalAnalysis

/-! ### §1: harmonic polynomials -/

/-- **[BCRS89, §1], p. 297**: the inner product `⟨f, g⟩_k = ∑_{|α|=k} α! f_α g_α` may also be
written as `⟨f, g⟩_k = f(∂ₓ)g`, `f(∂ₓ)` obtained by substituting `∂_{xᵢ}` for `xᵢ` in `f`. -/
theorem inner_eq_operator {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    (fischerOperator n p q).coeff 0 = fischerInner p q := sorry

/-- **[BCRS89, §1], p. 297**: `⟨|x|² f, g⟩_k = ⟨f, Δg⟩_{k−2}`. -/
theorem radiusSquared_adjoint {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (scalarRadiusSq n * p) q = fischerInner p (scalarLaplacian q) := sorry

/-- **[BCRS89, §1], p. 297**: for `n ≥ 1`, `𝒫_k = ℋ_k ⊕ |x|² 𝒫_{k−2}`, here in degree `j + 2`. -/
theorem fischer_splitting {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Disjoint (fischerMultiplePiece n (scalarRadiusSq n) j) (scalarHarmonicSubmodule n (j + 2)) ∧
      fischerMultiplePiece n (scalarRadiusSq n) j ⊔ scalarHarmonicSubmodule n (j + 2) =
        homogeneousSubmodule (Fin n) ℝ (j + 2) := sorry

/-- **[BCRS89, §1], p. 297**: the decomposition `𝒫_k = ℋ_k ⊕ |x|² 𝒫_{k−2}` is orthogonal: the
harmonic `h` is orthogonal to every `|x|² f`. -/
theorem fischer_splitting_orthogonal {n : ℕ} {h : MvPolynomial (Fin n) ℝ} (hh : ScalarHarmonic h)
    (p : MvPolynomial (Fin n) ℝ) :
    fischerInner (scalarRadiusSq n * p) h = 0 := sorry

/-- **[BCRS89, (1)], p. 297**: for `n ≥ 1`, every `f_k ∈ 𝒫_k` is
`f_k = h_k + r² h_{k−2} + ⋯ + r^{2[k/2]} h_{k−2[k/2]}` with `h_j ∈ ℋ_j`. -/
theorem equation_1 {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    ∃ H : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ j ∈ Finset.range (d / 2 + 1), (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j)) ∧
        p = ∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H j := sorry

/-- **[BCRS89, (1)], p. 297**, uniqueness: the `h_j` of (1) are determined by `f_k`. -/
theorem equation_1_unique {n d : ℕ} (hn : 0 < n) {H H' : ℕ → MvPolynomial (Fin n) ℝ}
    (hH : ∀ j ∈ Finset.range (d / 2 + 1), (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j))
    (hH' : ∀ j ∈ Finset.range (d / 2 + 1), (H' j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H' j))
    (heq : (∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H j) =
      ∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H' j) :
    ∀ j ∈ Finset.range (d / 2 + 1), H j = H' j := sorry

/-- **[BCRS89, §1], p. 298**: `Δ(r^{2l} h_{k−2l}) = (2l)(2k − 2l + n − 2) r^{2l−2} h_{k−2l}` for
`l > 0` and `h_{k−2l}` harmonic, here for `l = m + 1` and `h` of degree `k`. -/
theorem laplacian_radiusPower {n k : ℕ} (m : ℕ) {H : MvPolynomial (Fin n) ℝ}
    (hH : H ∈ scalarHarmonicSubmodule n k) :
    scalarLaplacian (scalarRadiusSq n ^ (m + 1) * H) =
      (2 * (m + 1) * (2 * k + n + 2 * m)) • (scalarRadiusSq n ^ m * H) := sorry

/-- **[BCRS89, (2)], p. 298**: for `n ≥ 1`, a polynomial `f` of degree `m` is
`f = ∑_{j=0}^{[m/2]} r^{2j} h_{m−2j}` with `Δh_{m−2j} = 0`. -/
theorem equation_2 {n : ℕ} (hn : 0 < n) {m : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ m) :
    ∃ h : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ j, ScalarHarmonic (h j) ∧ (h j).totalDegree ≤ m - 2 * j) ∧
        p = ∑ j ∈ Finset.range (m / 2 + 1), scalarRadiusSq n ^ j * h j := sorry

/-- **[BCRS89, (2)], p. 298**, uniqueness: two expansions `∑ r^{2j} hⱼ` with harmonic `hⱼ` that
agree have the same terms. -/
theorem equation_2_unique {n : ℕ} (hn : 0 < n) {m : ℕ} {h h' : ℕ → MvPolynomial (Fin n) ℝ}
    (hh : ∀ j, ScalarHarmonic (h j)) (hh' : ∀ j, ScalarHarmonic (h' j))
    (heq : ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * h j =
      ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * h' j) :
    ∀ j < m, h j = h' j := sorry

/-! ### §2: monogenic polynomials -/

/-- **[BCRS89, §2], p. 299**: `D` splits the Laplacian, `D² = −Δ`. -/
theorem dirac_sq {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDirac (polynomialDirac f) = -polynomialLaplacian f := sorry

/-- **[BCRS89, §2, Proposition], p. 299**: for `n ≥ 1`, `𝒫_k = 𝓜_k ⊕ x 𝒫_{k−1}`, here in degree
`k + 1`. -/
theorem proposition {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (homogeneousCliffordSubmodule n (k + 1)).restrictScalars ℝ =
        homogeneousMonogenicSubmodule n (k + 1) ⊔
          ((homogeneousCliffordSubmodule n k).restrictScalars ℝ).map polynomialPositionLinearMap ∧
      Disjoint (homogeneousMonogenicSubmodule n (k + 1))
        (((homogeneousCliffordSubmodule n k).restrictScalars ℝ).map polynomialPositionLinearMap) := sorry

/-- **[BCRS89, §2, proof of the Proposition], p. 299**: the decomposition is orthogonal: a monogenic
`g` is orthogonal to every `x f`. -/
theorem proposition_orthogonal {n : ℕ} {g : CliffordPolynomial n} (hg : PolynomialMonogenic g)
    (f : CliffordPolynomial n) :
    cliffordFischerInner (polynomialPosition f) g = 0 := sorry

/-- **[BCRS89, §2, proof of the Proposition], p. 299**: `⟨x f, g⟩_k = −⟨f, Dg⟩_{k−1}`. -/
theorem position_adjoint {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordFischerInner (polynomialPosition f) g = -cliffordFischerInner f (polynomialDirac g) := sorry

/-- **[BCRS89, §2, (∗)], p. 299**: the inner product `(f, g)_k = ∑ α! f̄_α g_α` "may also be written
as `(f, g)_k = f̄(∂ₓ)g`", `f̄(∂ₓ)` obtained by substituting `∂_{xᵢ}` for `xᵢ` in `f̄`: stated as the
constant term of `f̄(∂ₓ)g`, for all `R_n`-valued polynomials. -/
theorem equation_star {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordConstantTerm n (cliffordFischerOperator n f g) = cliffordFischerInner f g := sorry

/-- **[BCRS89, (3)], p. 299**: for `n ≥ 1`, every `f_k ∈ 𝒫_k` is
`f_k = m_k + x m_{k−1} + x² m_{k−2} + ⋯ + x^k m_0` with `m_j ∈ 𝓜_j`. -/
theorem equation_3 {n d : ℕ} (hn : 0 < n) (f : HomogeneousCliffordPolynomial n d) :
    ∃ M : ℕ → CliffordPolynomial n,
      (∀ s ∈ Finset.range (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - s)) ∧
        f.1 = Finset.sum (Finset.range (d + 1)) (fun s => polynomialPositionPower s (M s)) := sorry

/-- **[BCRS89, (3)], p. 299**, uniqueness: two expansions `∑ xʲ mⱼ` with monogenic `mⱼ` that agree
have the same terms. -/
theorem equation_3_unique {n : ℕ} (hn : 0 < n) {m : ℕ} {g g' : ℕ → CliffordPolynomial n}
    (hg : ∀ j, PolynomialMonogenic (g j)) (hg' : ∀ j, PolynomialMonogenic (g' j))
    (h : ∑ j ∈ Finset.range m, polynomialPositionPower j (g j) =
      ∑ j ∈ Finset.range m, polynomialPositionPower j (g' j)) :
    ∀ j < m, g j = g' j := sorry

/-- **[BCRS89, §2], pp. 299–300**: (3) refines (1), `h_j = m_j + x m_{j−1} ∈ ℋ_j`: for `n ≥ 1`,
`ℋ_{k+1} = 𝓜_{k+1} + x 𝓜_k`. -/
theorem harmonic_eq_monogenic_add_position {n k : ℕ} (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
      homogeneousMonogenicSubmodule n (k + 1) ⊔ homogeneousMonogenicPositionSubmodule n k := sorry

/-- **[BCRS89, §2], p. 299**: `x² = −r²`. -/
theorem position_sq {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPosition (polynomialPosition f) = -polynomialRadiusSq f := sorry

/-- **[BCRS89, §2], p. 299**: `D(x m_{j−1}) = (2 − n − 2j) m_{j−1}`, here for `m ∈ 𝓜_k`,
`k = j − 1`. -/
theorem dirac_position_monogenic {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic f) :
    polynomialDirac (polynomialPosition f) = -((2 * k + n) • f) := sorry

/-- **[BCRS89, §2], p. 299**: the components `f_A` of an `(l)`-monogenic function, `f ∈ Cˡ(Ω)` with
`Dˡf = 0` in `Ω`, are polyharmonic, `Δ^{[(l+1)/2]} f_A = 0` in `Ω`.  The paper prints
`Δ^{2[(l+1)/2]} f_A = 0`, "`2[(l + 1)/2]`-harmonic", which this implies; its reason,
`D^{2[(l+1)/2]} f = 0` with `D² = −Δ`, gives the exponent `[(l + 1)/2]` (README errata). -/
theorem components_polyharmonic {n l : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn l f Ω)
    (hD : ∀ y ∈ Ω, (smoothDirac^[l] f) y = 0) (A : Finset (Fin n)) {x : EuclideanPoint n}
    (hx : x ∈ Ω) :
    euclideanCliffordCoordinateEquiv n ((smoothLaplacian^[(l + 1) / 2] f) x) A = 0 := sorry

/-! ### §3: polyharmonic and polymonogenic polynomials -/

/-- **[BCRS89, (4)], p. 300**: for `n ≥ 1` and `l ≥ 1`, bracketing the terms of (3) `l` by `l`,
`f_k = v_k + x^l v_{k−l} + ⋯` uniquely with `D^l vⱼ = 0`:
`𝒫_k = ⨁_{j ≤ k/l} x^{lj} (ker Dˡ ∩ 𝒫_{k−lj})`. -/
theorem equation_4 {n l : ℕ} (hn : 0 < n) (hl : 0 < l) (d : ℕ) :
    DirectSum.IsInternal fun j : Fin (d / l + 1) =>
      (polymonogenicPiece n l d j).comap
        ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).subtype := sorry

/-- **[BCRS89, §3], p. 300**: `(2l)`-monogenicity is equivalent to `(l)`-harmonicity. -/
theorem polymonogenic_iff_polyharmonic {n : ℕ} (m : ℕ) (f : CliffordPolynomial n) :
    polynomialDiracIterate (2 * m) f = 0 ↔ polynomialLaplacian^[m] f = 0 := sorry

/-- **[BCRS89, §3], p. 300**: for even `l = 2m`, (4) regroups the harmonic decomposition (1): for
`n ≥ 1` and `m ≥ 1`, `𝒫_k = ⨁_{i ≤ k/2m} r^{2mi} (ker Δᵐ ∩ 𝒫_{k−2mi})`; for `m = 2` it is
biharmonic. -/
theorem equation_4_even {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (d : ℕ) :
    DirectSum.IsInternal fun i : Fin (d / 2 / m + 1) =>
      (polyharmonicPiece n m d i).comap (homogeneousSubmodule (Fin n) ℝ d).subtype := sorry

/-! ### §4: the pseudo-metric case -/

/-- **[BCRS89, §4], p. 301**: the classical formulae about Laplacians of homogeneous polynomials go
through for `Δ̃`: `Δ̃(r̃^{2(l+1)} h) = 2(l + 1)(2d + 2l + n) r̃^{2l} h` for `h` of degree `d` with
`Δ̃h = 0`. -/
theorem pseudoLaplacian_radiusPower {n d : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    {h : MvPolynomial (Fin n) ℝ} (hh : h.IsHomogeneous d) (hker : pseudoLaplacian β h = 0) (l : ℕ) :
    pseudoLaplacian β (pseudoRadiusSq β ^ (l + 1) * h) =
      ((2 * (l + 1) * (2 * d + 2 * l + n) : ℕ) : ℝ) • (pseudoRadiusSq β ^ l * h) := sorry

/-- **[BCRS89, §4], p. 301**: for `n ≥ 1`, every homogeneous `f_k` is
`f_k = h̃_k + r̃² h̃_{k−2} + ⋯ + r̃^{2[k/2]} h̃_{k−2[k/2]}`, `h̃_j` homogeneous of degree `j` with
`Δ̃h̃_j = 0`. -/
theorem pseudo_harmonic_decomposition {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (k : ℕ) {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous k) :
    ∃ h : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ i, (h i).IsHomogeneous (k - 2 * i) ∧ pseudoLaplacian β (h i) = 0) ∧
        f = ∑ i ∈ Finset.range (k / 2 + 1), pseudoRadiusSq β ^ i * h i := sorry

/-- **[BCRS89, §4], p. 301**, uniqueness: two expansions `∑ r̃^{2i} h̃ᵢ` with `Δ̃h̃ᵢ = 0` that agree
have the same terms. -/
theorem pseudo_harmonic_decomposition_unique {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0)
    (hn : 0 < n) (N : ℕ) {h h' : ℕ → MvPolynomial (Fin n) ℝ}
    (hh : ∀ i, pseudoLaplacian β (h i) = 0) (hh' : ∀ i, pseudoLaplacian β (h' i) = 0)
    (heq : ∑ i ∈ Finset.range N, pseudoRadiusSq β ^ i * h i =
      ∑ i ∈ Finset.range N, pseudoRadiusSq β ^ i * h' i) :
    ∀ i < N, h i = h' i := sorry

/-- **[BCRS89, §4], p. 301**: in `R_{p,q}`, `eᵢeⱼ + eⱼeᵢ = 2δᵢⱼβᵢ`, the case `i = j`. -/
theorem basis_mul_self {n : ℕ} (β : Fin n → ℝ) (i : Fin n) :
    pseudoBasis β i * pseudoBasis β i = algebraMap ℝ _ (β i) := sorry

/-- **[BCRS89, §4], p. 301**: in `R_{p,q}`, `eᵢeⱼ + eⱼeᵢ = 2δᵢⱼβᵢ`, the case `i ≠ j`. -/
theorem basis_anticomm {n : ℕ} (β : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    pseudoBasis β i * pseudoBasis β j + pseudoBasis β j * pseudoBasis β i = 0 := sorry

/-- **[BCRS89, §4], p. 301**: for `x = ∑ xᵢeᵢ`, `x² = r̃²`. -/
theorem pseudoPosition_sq {n : ℕ} (β : Fin n → ℝ) :
    pseudoPosition β * pseudoPosition β = 1 ⊗ₜ pseudoRadiusSq β := sorry

/-- **[BCRS89, §4], p. 301**: the pseudo-Dirac operator `D̃ = ∑ eᵢ⁻¹∂_{xᵢ}` has `D̃² = Δ̃`. -/
theorem pseudoDirac_sq {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) :
    pseudoDirac β * pseudoDirac β = LinearMap.lTensor _ (pseudoLaplacian β) := sorry

/-- **[BCRS89, §4, (a)], p. 301**: for `n ≥ 1`, a homogeneous `f_k` is
`p̃_k + x p̃_{k−1} + ⋯ + x^k p̃_0` with `D̃p̃_j = 0`. -/
theorem section4_a {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) (k : ℕ)
    {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β k) :
    ∃ p : ℕ → PseudoCliffordPolynomial β,
      (∀ j, p j ∈ pseudoHomogeneous β (k - j) ∧ pseudoDirac β (p j) = 0) ∧
        f = ∑ j ∈ Finset.range (k + 1), pseudoPosition β ^ j * p j := sorry

/-- **[BCRS89, §4, (b)], p. 301**: for `n ≥ 1`, a polynomial `f`, not necessarily homogeneous, is
`p̃_k + x p̃_{k−1} + ⋯ + x^k p̃_0` with `D̃p̃_j = 0`. -/
theorem section4_b {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (f : PseudoCliffordPolynomial β) :
    ∃ N, ∃ p : ℕ → PseudoCliffordPolynomial β, (∀ j, pseudoDirac β (p j) = 0) ∧
      f = ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p j := sorry

/-- **[BCRS89, §4, (a)–(b)], p. 301**, uniqueness: two expansions `∑ xʲ p̃ⱼ` with `D̃p̃ⱼ = 0` that
agree have the same terms. -/
theorem section4_ab_unique {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) (N : ℕ)
    {p p' : ℕ → PseudoCliffordPolynomial β} (hp : ∀ j, pseudoDirac β (p j) = 0)
    (hp' : ∀ j, pseudoDirac β (p' j) = 0)
    (h : ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p j =
      ∑ j ∈ Finset.range N, pseudoPosition β ^ j * p' j) :
    ∀ j < N, p j = p' j := sorry

/-- **[BCRS89, §4, (c)], p. 301**: for `n ≥ 1` and `l ≥ 1`, a homogeneous `f_k` is
`ṽ_k + x^l ṽ_{k−l} + ⋯` with `D̃^l ṽ_j = 0`. -/
theorem section4_c {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {l : ℕ}
    (hl : 0 < l) (k : ℕ) {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β k) :
    ∃ v : ℕ → PseudoCliffordPolynomial β,
      (∀ t, v t ∈ pseudoHomogeneous β (k - l * t) ∧ (pseudoDirac β ^ l) (v t) = 0) ∧
        f = ∑ t ∈ Finset.range (k + 1), pseudoPosition β ^ (l * t) * v t := sorry

/-- **[BCRS89, §4, (d)], p. 301**: for `n ≥ 1` and `l ≥ 1`, any polynomial `f` is
`ṽ_k + x^l ṽ_{k−l} + ⋯` with `D̃^l ṽ_j = 0`. -/
theorem section4_d {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {l : ℕ}
    (hl : 0 < l) (f : PseudoCliffordPolynomial β) :
    ∃ T, ∃ v : ℕ → PseudoCliffordPolynomial β, (∀ t, (pseudoDirac β ^ l) (v t) = 0) ∧
      f = ∑ t ∈ Finset.range T, pseudoPosition β ^ (l * t) * v t := sorry

/-- **[BCRS89, §4, (c)–(d)], p. 301**, uniqueness: two expansions `∑ x^{lt} ṽ_t` with
`D̃^l ṽ_t = 0` that agree have the same terms. -/
theorem section4_cd_unique {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {l : ℕ}
    (T : ℕ) {v v' : ℕ → PseudoCliffordPolynomial β} (hv : ∀ t, (pseudoDirac β ^ l) (v t) = 0)
    (hv' : ∀ t, (pseudoDirac β ^ l) (v' t) = 0)
    (h : ∑ t ∈ Finset.range T, pseudoPosition β ^ (l * t) * v t =
      ∑ t ∈ Finset.range T, pseudoPosition β ^ (l * t) * v' t) :
    ∀ t < T, v t = v' t := sorry

/-! ### §5: inversion of the (pseudo) Laplacian and (pseudo) Dirac operator -/

/-- **[BCRS89, §5], p. 302**: for `n ≥ 1` and a polynomial `f`, there is a unique `g` with
`Δg = f` and `g = |x|² g'`. -/
theorem section5_laplacian {n : ℕ} (hn : 0 < n) (f : MvPolynomial (Fin n) ℝ) :
    ∃! g, (∃ g', g = scalarRadiusSq n * g') ∧ scalarLaplacian g = f := sorry

/-- **[BCRS89, §5], p. 302**, the degree: for `f` homogeneous of degree `m`, that `g` is
homogeneous of degree `m + 2`. -/
theorem section5_laplacian_degree {n : ℕ} (hn : 0 < n) {m : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous m) {g g' : MvPolynomial (Fin n) ℝ} (hg : g = scalarRadiusSq n * g')
    (hD : scalarLaplacian g = f) : g.IsHomogeneous (m + 2) := sorry

/-- **[BCRS89, §5, (a)], p. 302**: for `n ≥ 1` and a polynomial `f`, there is a unique `g₁` with
`Dg₁ = f` and `g₁ = x g₁'`. -/
theorem section5_a {n : ℕ} (hn : 0 < n) (f : CliffordPolynomial n) :
    ∃! g : CliffordPolynomial n, (∃ q, g = polynomialPosition q) ∧ polynomialDirac g = f := sorry

/-- **[BCRS89, §5, (a)], p. 302**, the degree: for `f` homogeneous of degree `m`, that `g₁` is
homogeneous of degree `m + 1`. -/
theorem section5_a_degree {n : ℕ} (hn : 0 < n) {m : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n m) {g g' : CliffordPolynomial n}
    (hg : g = polynomialPosition g') (hD : polynomialDirac g = f) :
    g ∈ homogeneousCliffordSubmodule n (m + 1) := sorry

/-- **[BCRS89, §5, (b)], p. 302**: for `n ≥ 1` and a polynomial `f`, there is a unique `g̃` of the
form `g̃ = r̃² g̃'` with `Δ̃g̃ = f`. -/
theorem section5_b {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (f : MvPolynomial (Fin n) ℝ) :
    ∃! g, (∃ g', g = pseudoRadiusSq β * g') ∧ pseudoLaplacian β g = f := sorry

/-- **[BCRS89, §5, (b)], p. 302**, the degree: for `f` homogeneous of degree `m`, that `g̃` is
homogeneous of degree `m + 2`. -/
theorem section5_b_degree {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous m) {g g' : MvPolynomial (Fin n) ℝ}
    (hg : g = pseudoRadiusSq β * g') (hD : pseudoLaplacian β g = f) :
    g.IsHomogeneous (m + 2) := sorry

/-- **[BCRS89, §5, (c)], p. 302**: for `n ≥ 1` and a polynomial `f`, there is a unique `g̃₁` of the
form `g̃₁ = x g̃₁'` with `D̃g̃₁ = f`. -/
theorem section5_c {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n)
    (f : PseudoCliffordPolynomial β) :
    ∃! g, (∃ g', g = pseudoPosition β * g') ∧ pseudoDirac β g = f := sorry

/-- **[BCRS89, §5, (c)], p. 302**, the degree: for `f` homogeneous of degree `m`, that `g̃₁` is
homogeneous of degree `m + 1`. -/
theorem section5_c_degree {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) (hn : 0 < n) {m : ℕ}
    {f : PseudoCliffordPolynomial β} (hf : f ∈ pseudoHomogeneous β m)
    {g g' : PseudoCliffordPolynomial β} (hg : g = pseudoPosition β * g')
    (hD : pseudoDirac β g = f) : g ∈ pseudoHomogeneous β (m + 1) := sorry

/-! ### The worked examples (§§1–5) -/

/-- **[BCRS89, Example 1.1], p. 298**: `HHD(x₁³ + x₂³, 3, x, 2, r²) = ¼x₁³ + ¼x₂³ − ¾x₁²x₂ − ¾x₁x₂²
+ r²(¾x₁ + ¾x₂)`: the two terms are the decomposition (1) of `x₁³ + x₂³` in `ℝ²`, `h₃ ∈ ℋ₃`,
`h₁ ∈ ℋ₁`. -/
theorem example_1_1 (h₃ h₁ : MvPolynomial (Fin 2) ℝ)
    (h₃_eq : h₃ = C (1 / 4) * X 0 ^ 3 + C (1 / 4) * X 1 ^ 3 - C (3 / 4) * X 0 ^ 2 * X 1 -
      C (3 / 4) * X 0 * X 1 ^ 2)
    (h₁_eq : h₁ = C (3 / 4) * X 0 + C (3 / 4) * X 1) :
    X 0 ^ 3 + X 1 ^ 3 = h₃ + scalarRadiusSq 2 * h₁ ∧
      h₃ ∈ scalarHarmonicSubmodule 2 3 ∧ h₁ ∈ scalarHarmonicSubmodule 2 1 := sorry

/-- **[BCRS89, Example 1.2], p. 298**: `HD(x₁ + x₂ + x₁³ + x₂³, x, 2, r²) =
¼x₂³ − ¾x₂²x₁ − ¾x₂x₁² + x₂ + ¼x₁³ + x₁ + r²(¾x₂ + ¾x₁)`: the two terms are the decomposition
(2), `m = 3`, harmonic of degrees at most `3` and `1`. -/
theorem example_1_2 (h h' : MvPolynomial (Fin 2) ℝ)
    (h_eq : h = C (1 / 4) * X 1 ^ 3 - C (3 / 4) * X 1 ^ 2 * X 0 - C (3 / 4) * X 1 * X 0 ^ 2 +
      X 1 + C (1 / 4) * X 0 ^ 3 + X 0)
    (h'_eq : h' = C (3 / 4) * X 1 + C (3 / 4) * X 0) :
    X 0 + X 1 + X 0 ^ 3 + X 1 ^ 3 = h + scalarRadiusSq 2 * h' ∧
      (ScalarHarmonic h ∧ h.totalDegree ≤ 3) ∧ (ScalarHarmonic h' ∧ h'.totalDegree ≤ 1) := sorry

/-- **[BCRS89, Example 2.1], p. 300**: `HMD((x₁³ + x₂³)e₀, 3, x, 2, x)`, the four terms printed are
the decomposition (3), `m_j ∈ 𝓜_j`. -/
theorem example_2_1 (m₀ m₁ m₂ m₃ : CliffordPolynomial 2)
    (m₀_eq : m₀ = ((3 / 8 : ℝ) • euclideanCliffordGenerator 0 +
      (3 / 8 : ℝ) • euclideanCliffordGenerator 1) ⊗ₜ 1)
    (m₁_eq : m₁ = ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ
      (X 1 - X 0) - ((3 / 8 : ℝ) • 1) ⊗ₜ (X 0 + X 1))
    (m₂_eq : m₂ = ((1 / 8 : ℝ) • euclideanCliffordGenerator 1) ⊗ₜ (X 0 ^ 2 - X 1 ^ 2) +
      ((1 / 8 : ℝ) • euclideanCliffordGenerator 0) ⊗ₜ (X 1 ^ 2 - X 0 ^ 2) +
      ((1 / 4 : ℝ) • (euclideanCliffordGenerator 0 + euclideanCliffordGenerator 1)) ⊗ₜ
        (X 0 * X 1))
    (m₃_eq : m₃ = ((1 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1 + 1))
        ⊗ₜ (X 1 ^ 3) +
      ((1 / 8 : ℝ) • (-(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) + 1)) ⊗ₜ
        (X 0 ^ 3) +
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ
        (X 0 * X 1 ^ 2 - X 0 ^ 2 * X 1) -
      ((3 / 8 : ℝ) • 1) ⊗ₜ (X 0 * X 1 ^ 2 + X 0 ^ 2 * X 1)) :
    (1 : EuclideanCliffordAlgebra 2) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) =
        polynomialPositionPower 3 m₀ + polynomialPositionPower 2 m₁ + polynomialPosition m₂ + m₃ ∧
      m₀ ∈ homogeneousMonogenicSubmodule 2 0 ∧ m₁ ∈ homogeneousMonogenicSubmodule 2 1 ∧
        m₂ ∈ homogeneousMonogenicSubmodule 2 2 ∧ m₃ ∈ homogeneousMonogenicSubmodule 2 3 := sorry

/-- **[BCRS89, Example 3.1], p. 300**, first line: `HPMD(x₁³ + x₂³, 3, x, 2, x², 2) =
x²(−¾x₁ − ¾x₂) + (¼(x₁³ + x₂³) − ¾(x₁²x₂ + x₁x₂²))`: the decomposition (4), `l = 2`, the
terms annihilated by `D²`. -/
theorem example_3_1_l2 (v₁ v₃ : CliffordPolynomial 2)
    (v₁_eq : v₁ = (1 : EuclideanCliffordAlgebra 2) ⊗ₜ ((-(3 / 4) : ℝ) • X 0 - (3 / 4 : ℝ) • X 1))
    (v₃_eq : v₃ = (1 : EuclideanCliffordAlgebra 2) ⊗ₜ ((1 / 4 : ℝ) • (X 0 ^ 3 + X 1 ^ 3) -
      (3 / 4 : ℝ) • (X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2))) :
    (1 : EuclideanCliffordAlgebra 2) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) = polynomialPositionPower 2 v₁ + v₃ ∧
      (v₁ ∈ homogeneousCliffordSubmodule 2 1 ∧ polynomialDiracIterate 2 v₁ = 0) ∧
        (v₃ ∈ homogeneousCliffordSubmodule 2 3 ∧ polynomialDiracIterate 2 v₃ = 0) := sorry

/-- **[BCRS89, Example 3.1], p. 300**, second line, corrected: `HPMD(f₃, 3, x, 2, x³, 3)` for
`f₃ = (x₁³ + x₂³)e₀` is `x³(⅜e₁ + ⅜e₂) + ((⅝e₀ − ⅜e₁e₂)x₂³ + (⅝e₀ + ⅜e₁e₂)x₁³ + (⅜e₁e₂ − ⅜e₀)x₁x₂²
− (⅜e₁e₂ + ⅜e₀)x₁²x₂)`, the decomposition (4), `l = 3`; the paper prints `⅜e₀` for `⅝e₀` in the
first two terms (`example_3_1_l3_printed`). -/
theorem example_3_1_l3 (v₀ v₃ : CliffordPolynomial 2)
    (v₀_eq : v₀ = ((3 / 8 : ℝ) • euclideanCliffordGenerator 0 +
      (3 / 8 : ℝ) • euclideanCliffordGenerator 1) ⊗ₜ 1)
    (v₃_eq : v₃ = ((5 / 8 : ℝ) • 1 -
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 1 ^ 3) +
      ((5 / 8 : ℝ) • 1 +
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 0 ^ 3) +
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) -
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 * X 1 ^ 2) -
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) +
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 ^ 2 * X 1)) :
    (1 : EuclideanCliffordAlgebra 2) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) = polynomialPositionPower 3 v₀ + v₃ ∧
      (v₀ ∈ homogeneousCliffordSubmodule 2 0 ∧ polynomialDiracIterate 3 v₀ = 0) ∧
        (v₃ ∈ homogeneousCliffordSubmodule 2 3 ∧ polynomialDiracIterate 3 v₃ = 0) := sorry

/-- **[BCRS89, Example 4.1], p. 301**: `HGHD(x₁³ + x₂³, 3, x, 1, 1, a, r̃²) =
[r̃²(−¾a₂x₁ + ¾a₁x₂) + ¾a₂²x₂²x₁ + ¼a₂a₁x₂³ + ¼a₂a₁x₁³ + ¾a₁²x₂x₁²]/(a₁a₂)`: for `p = q = 1`,
`β = (−a₁, a₂)`, the two terms are the pseudo-harmonic decomposition of §4. -/
theorem example_4_1 {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₃ h₁ : MvPolynomial (Fin 2) ℝ)
    (h₃_eq : h₃ = C (a₁ * a₂)⁻¹ * (C (3 / 4 * a₂ ^ 2) * X 1 ^ 2 * X 0 +
      C (1 / 4 * a₂ * a₁) * X 1 ^ 3 + C (1 / 4 * a₂ * a₁) * X 0 ^ 3 +
      C (3 / 4 * a₁ ^ 2) * X 1 * X 0 ^ 2))
    (h₁_eq : h₁ = C (a₁ * a₂)⁻¹ * (C (-(3 / 4) * a₂) * X 0 + C (3 / 4 * a₁) * X 1)) :
    X 0 ^ 3 + X 1 ^ 3 = h₃ + pseudoRadiusSq ![-a₁, a₂] * h₁ ∧
      (h₃.IsHomogeneous 3 ∧ pseudoLaplacian ![-a₁, a₂] h₃ = 0) ∧
        (h₁.IsHomogeneous 1 ∧ pseudoLaplacian ![-a₁, a₂] h₁ = 0) := sorry

/-- **[BCRS89, Example 4.2], p. 301**: `HPGMD(x₁³ + x₂³, 3, x, 1, 1, a, x², 2) =
(x²(−¾a₂x₁ + ¾a₁x₂) + (¾a₂²x₂²x₁ + ¼a₂a₁x₂³ + ¼a₂a₁x₁³ + ¾a₁²x₂x₁²))/(a₁a₂)`: in `R_{1,1}`, the
decomposition of §4 (c), `l = 2`, the terms annihilated by `D̃²`. -/
theorem example_4_2 {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (h₃ h₁ : MvPolynomial (Fin 2) ℝ)
    (h₃_eq : h₃ = C (a₁ * a₂)⁻¹ * (C (3 / 4 * a₂ ^ 2) * X 1 ^ 2 * X 0 +
      C (1 / 4 * a₂ * a₁) * X 1 ^ 3 + C (1 / 4 * a₂ * a₁) * X 0 ^ 3 +
      C (3 / 4 * a₁ ^ 2) * X 1 * X 0 ^ 2))
    (h₁_eq : h₁ = C (a₁ * a₂)⁻¹ * (C (-(3 / 4) * a₂) * X 0 + C (3 / 4 * a₁) * X 1)) :
    (1 : CliffordAlgebra (pseudoQuadraticForm ![-a₁, a₂])) ⊗ₜ (X 0 ^ 3 + X 1 ^ 3) =
        pseudoPosition ![-a₁, a₂] ^ 2 * (1 ⊗ₜ h₁) + 1 ⊗ₜ h₃ ∧
      ((1 ⊗ₜ h₁ : PseudoCliffordPolynomial ![-a₁, a₂]) ∈ pseudoHomogeneous ![-a₁, a₂] 1 ∧
        (pseudoDirac ![-a₁, a₂] ^ 2) (1 ⊗ₜ h₁) = 0) ∧
      ((1 ⊗ₜ h₃ : PseudoCliffordPolynomial ![-a₁, a₂]) ∈ pseudoHomogeneous ![-a₁, a₂] 3 ∧
        (pseudoDirac ![-a₁, a₂] ^ 2) (1 ⊗ₜ h₃) = 0) := sorry

/-- **[BCRS89, Example 5.1], p. 302**: `IL(x₁³ + x₂³, x, 2) = 3/64 x₂⁵ − 1/64 x₂⁴x₁ + 1/32 x₂³x₁²
+ 1/32 x₂²x₁³ − 1/64 x₂x₁⁴ + 3/64 x₁⁵`: this `g` is homogeneous of degree `m + 2 = 5`, of the
form `g = |x|²g'`, and `Δg = x₁³ + x₂³`, so it is the `g` of `section5_laplacian`. -/
theorem example_5_1 (g : MvPolynomial (Fin 2) ℝ)
    (g_eq : g = C (3 / 64) * X 1 ^ 5 - C (1 / 64) * X 1 ^ 4 * X 0 + C (1 / 32) * X 1 ^ 3 * X 0 ^ 2 +
      C (1 / 32) * X 1 ^ 2 * X 0 ^ 3 - C (1 / 64) * X 1 * X 0 ^ 4 + C (3 / 64) * X 0 ^ 5) :
    g.IsHomogeneous 5 ∧ (∃ g', g = scalarRadiusSq 2 * g') ∧
      scalarLaplacian g = X 0 ^ 3 + X 1 ^ 3 := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BCRS89, §4], p. 301**, as printed: the pseudo-Dirac operator `D̃ = ∑_{i=1}^{p} eᵢ⁻¹∂_{xᵢ}`
of `R_{p,q}`, `n = p + q`, does not square to `Δ̃` when `q ≥ 1`. -/
theorem section4_pseudoDirac_printed {p q : ℕ} (hq : 0 < q) {β : Fin (p + q) → ℝ}
    (hβ : ∀ i, β i ≠ 0) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
        LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
          LinearMap.lTensor _ (pderiv i).toLinearMap) *
      (∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => (i : ℕ) < p),
        LinearMap.rTensor _ (LinearMap.mulLeft ℝ (pseudoBasisInv β i)) *
          LinearMap.lTensor _ (pderiv i).toLinearMap) ≠
      LinearMap.lTensor _ (pseudoLaplacian β) := sorry

/-- **[BCRS89, §5 (c)], p. 302**, as printed: `IGD(f)` is "the unique polynomial `g̃₁` of degree
`m + 1` of the form `g̃₁ = x g̃₁'` satisfying `Δ̃g̃₁ = f`"; for `f = 1`, `m = 0`, there is none. -/
theorem section5_c_printed {n : ℕ} {β : Fin n → ℝ} (hβ : ∀ i, β i ≠ 0) :
    ¬ ∃ g ∈ pseudoHomogeneous β (0 + 1), (∃ g', g = pseudoPosition β * g') ∧
      LinearMap.lTensor _ (pseudoLaplacian β) g = 1 := sorry

/-- **[BCRS89, §2], p. 299**, as printed: the components `f_A` of an `(l)`-monogenic function,
`f ∈ Cˡ(Ω)` with `Dˡf = 0` in `Ω`, "are `2[(l + 1)/2]`-harmonic, i.e. `Δ^{2[(l+1)/2]} f_A = 0` in
`Ω`".  The printed claim holds: it is weaker than `Δ^{[(l+1)/2]} f_A = 0`, which the printed
reason `D² = −Δ` gives (`components_polyharmonic`). -/
theorem section2_polyharmonic_printed {n l : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn l f Ω) (hD : ∀ y ∈ Ω, (smoothDirac^[l] f) y = 0)
    (A : Finset (Fin n)) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    euclideanCliffordCoordinateEquiv n ((smoothLaplacian^[2 * ((l + 1) / 2)] f) x) A = 0 := sorry

/-- **[BCRS89, §3, (4)], p. 300**, as printed: "a unique decomposition … in terms of
`(l)`-monogenic polynomials `f_k = v_k + x^l v_{k−1} + ⋯`, `D^l v_j = 0`", the coefficient of
`x^{lj}` of degree `k − j` (§4 (c)–(d), p. 301, print the same), fails to exist for `l = 2`,
`k = 2`, `f_2 = x²`, `n ≥ 1`: the degree-`2` part of the sum is `v_2`, and `D² x² = 2n ≠ 0`. -/
theorem equation_4_printed {n : ℕ} (hn : 0 < n) :
    ¬ ∀ (l k : ℕ) (f : CliffordPolynomial n), 0 < l → f ∈ homogeneousCliffordSubmodule n k →
      ∃ v : ℕ → CliffordPolynomial n,
        (∀ j, v j ∈ homogeneousCliffordSubmodule n j ∧ polynomialDiracIterate l (v j) = 0) ∧
          f = ∑ j ∈ Finset.range (k + 1), polynomialPositionPower (l * j) (v (k - j)) := sorry

/-- **[BCRS89, Example 3.1], p. 300**, second line, as printed: the degree-`3` part
`(⅜e₀ − ⅜e₁e₂)x₂³ + (⅜e₀ + ⅜e₁e₂)x₁³ + (⅜e₁e₂ − ⅜e₀)x₁x₂² − (⅜e₁e₂ + ⅜e₀)x₁²x₂` is not
`(3)`-monogenic, `D³v₃ = ³⁄₂(e₁ + e₂) ≠ 0`, whatever `f₃` is; the decomposition has `⅝e₀` for the
first two `⅜e₀` (`example_3_1_l3`). -/
theorem example_3_1_l3_printed (v₃ : CliffordPolynomial 2)
    (v₃_eq : v₃ = ((3 / 8 : ℝ) • 1 -
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 1 ^ 3) +
      ((3 / 8 : ℝ) • 1 +
        (3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)) ⊗ₜ (X 0 ^ 3) +
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) -
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 * X 1 ^ 2) -
      ((3 / 8 : ℝ) • (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) +
        (3 / 8 : ℝ) • 1) ⊗ₜ (X 0 ^ 2 * X 1)) :
    polynomialDiracIterate 3 v₃ ≠ 0 := sorry

end CliffordAnalysis.Comparator.BCRS89
