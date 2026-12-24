/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import ClassicalAnalysis.SpecialFunctions.LaguerreRodrigues
public import ClassicalAnalysis.SpecialFunctions.LaguerreCompleteness
public import CliffordAnalysis.Transform.CliffordLaguerreCK
public import CliffordAnalysis.Transform.CliffordLaguerreCWT

/-!
# The comparator challenge: [BDeSS04]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2004CliffordLaguerreTransform.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Topology Real Set Polynomial

open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSS04

/-! ## §1: the continuous wavelet transform (pp. 1–3) -/

/-- **[BDeSS04, §1]**, p. 2: an admissible `ψ ∈ L¹` has `∫ ψ = 0`. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 := sorry

/-- **[BDeSS04, §1]**, p. 2: an admissible real `ψ ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} := sorry

/-- **[BDeSS04, §1]**, p. 2: with vanishing moments up to degree `N` the CWT filters out polynomial
behaviour of the signal up to degree `N`. -/
theorem section_1_moments {g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)} {N : ℕ}
    (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0) {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq : q ∈ polyBelow 1 (N + 1)) (c : CliffordCoordVec 1) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin 1)) : cliffordWaveletTransform g (fun x => q x • c) a b = 0 := sorry

/-! ## §2: Clifford analysis (pp. 3–6) -/

/-- **[BDeSS04, §2]**, p. 3: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 := sorry

/-- **[BDeSS04, §2]**, p. 4: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j := sorry

/-- **[BDeSS04, §2]**, p. 4: in `ℂ_m` the conjugation has `ī = −i`. -/
theorem section_2_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v := sorry

/-- **[BDeSS04, §2]**, p. 4: the inversion is the anti-involution with `eⱼ† = eⱼ`. -/
theorem section_2_inversion {m : ℕ} (j : Fin m) :
    CliffordAlgebra.reverse (euclideanCliffordGenerator j) = euclideanCliffordGenerator j := sorry

/-- **[BDeSS04, §2]**, p. 4: `x y = −⟨x, y⟩ + x ∧ y`. -/
theorem section_2_product {m : ℕ} (x y : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      wedgeBivector x y - algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ y) := sorry

/-- **[BDeSS04, §2]**, p. 4: `x² = −|x|²`. -/
theorem section_2_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDeSS04, §2]**, p. 4: `Spin(m)` covers `SO(m)`. -/
theorem section_2_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
      {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} := sorry

/-- **[BDeSS04, §2]**, p. 4: the covering is two-fold. -/
theorem section_2_two_fold {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔ (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 := sorry

/-- **[BDeSS04, §2]**, p. 5: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

/-- **[BDeSS04, §2]**, p. 5: `Δ_{m+1} = (∂_{x₀} + ∂)(∂_{x₀} + ∂̄)`, on CK polynomials. -/
theorem section_2_laplace_ck {m : ℕ} (f : CKPolynomial m) : ckDirac (ckConjugateDirac f) = ckLaplacian f := sorry

/-- **[BDeSS04, §2]**, p. 5: a real-analytic function on an open `Ω ⊆ ℝᵐ` has a CK extension, monogenic
on an `x₀`-normal neighbourhood of `Ω`. -/
theorem section_2_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x := sorry

/-- **[BDeSS04, §2]**, p. 5: the CK extension is unique on an `x₀`-normal neighbourhood. -/
theorem section_2_ck_unique {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)} {U : Set (ℝ × EuclideanPoint m)}
    (hU : IsX0NormalNhd Ω U) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U) (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) :
    Set.EqOn F₁ F₂ U := sorry

/-- **[BDeSS04, §2]**, p. 5: the CK extension is `F(x₀, x) = ∑ₖ (−1)ᵏ x₀ᵏ/k! ∂ᵏ f(x)` near `x₀ = 0`, in
coordinates. -/
theorem section_2_ck_series {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, F (0, y) = f y) {x : EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k.factorial) •
          euclideanCliffordCoordinateEquiv m ((fun g => -smoothDirac g)^[k] f x))
        (euclideanCliffordCoordinateEquiv m (F (t, x))) := sorry

/-- **[BDeSS04, §2]**, p. 6: `zⱼ ⊙ zₖ = CK(xⱼxₖ) = ½(zⱼzₖ + zₖzⱼ)`. -/
theorem section_2_ck_product {m : ℕ} (j k : Fin m) :
    ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        ckFueterMonomial 1 (Finsupp.single j 1 + Finsupp.single k 1) ∧
      ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        (2 : ℝ)⁻¹ • (ckFueterVariable j * ckFueterVariable k + ckFueterVariable k * ckFueterVariable j) := sorry

/-- **[BDeSS04, §2]**, p. 6: the Clifford–Heaviside functions `P^± = ½(1 ± i x/|x|)` satisfy
`P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`, `(P⁺)² = P⁺`, `(P⁻)² = P⁻`, `x ≠ 0`. -/
theorem section_2_heaviside {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    heavisidePos m x + heavisideNeg m x = cliffordC m 1 ∧
      cliffordCoordMul (heavisidePos m x) (heavisideNeg m x) = 0 ∧
      cliffordCoordMul (heavisideNeg m x) (heavisidePos m x) = 0 ∧
      cliffordCoordMul (heavisidePos m x) (heavisidePos m x) = heavisidePos m x ∧
      cliffordCoordMul (heavisideNeg m x) (heavisideNeg m x) = heavisideNeg m x := sorry

/-! ## §3: the Clifford–Laguerre polynomials (pp. 6–9) -/

/-- **[BDeSS04, §3]**, p. 6: the Rodrigues formula of the generalized Laguerre polynomials,
`L_n^{(α)}(x) = x^{−α} eˣ/n! dⁿ/dxⁿ(e^{−x} x^{n+α})`, `x > 0`. -/
theorem section_3_laguerre_rodrigues (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (generalizedLaguerre α n).eval x =
      x ^ (-α) * Real.exp x / n.factorial * iteratedDeriv n (fun t => Real.exp (-t) * t ^ ((n : ℝ) + α)) x := sorry

/-- **[BDeSS04, §3]**, p. 6: the orthogonality relation
`∫₀^∞ L_m^{(α)} L_n^{(α)} x^α e^{−x} dx = Γ(1 + α) C(n + α, n) δ_{m,n}`, `α > −1`. -/
theorem section_3_laguerre_orthogonality {α : ℝ} (hα : -1 < α) (n k : ℕ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t *
        (generalizedLaguerre α k).eval t =
      if n = k then Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n else 0 := sorry

/-- **[BDeSS04, §3]**, p. 6: the generalized Laguerre polynomials are complete, `α > −1`: a measurable
`f` on `(0, ∞)` with `∫₀^∞ f² x^α e^{−x} dx < ∞`, orthogonal to every `L_n^{(α)}`, vanishes a.e. -/
theorem section_3_laguerre_complete {α : ℝ} (hα : -1 < α) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : Integrable (fun t => Real.exp (-t) * t ^ α * f t ^ 2) (volume.restrict (Ioi 0)))
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t * f t = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 := sorry

/-- **[BDeSS04, §3]**, p. 6: in `L²([0, ∞[, x^α e^{−x})` an element orthogonal to every `L_n^{(α)}`
vanishes, `α > −1`. -/
theorem section_3_laguerre_complete_L2 {α : ℝ} (hα : -1 < α) {F : Lp ℝ 2 (laguerreMeasure α)}
    (h : ∀ n, inner ℝ (laguerreLp hα n) F = 0) : F = 0 := sorry

/-- **[BDeSS04, §3]**, p. 6: the generalized Laguerre polynomials, normalized, are an orthonormal basis of
`L²([0, ∞[, x^α e^{−x})`, `α > −1`. -/
theorem section_3_laguerre_basis {α : ℝ} (hα : -1 < α) :
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (laguerreMeasure α)), ⇑b = normalizedLaguerreLp hα := sorry

/-- **[BDeSS04, (1)–(2)]**, p. 7: `F = e^{−|x|}|x|^α P⁺` and `G = e^{−|x|}|x|^α P⁻` have CK extensions
`F* = F₁* + i F₂*`, `G* = F₁* − i F₂*` on an `x₀`-normal neighbourhood of `ℝᵐ ∖ {0}`: monogenic `F₁*`, `F₂*`
extending `F₁ = ½ e^{−r} r^α` and `F₂ = ½ e^{−r} r^{α−1} x`, `m ≥ 1`. -/
theorem formula_1_2 {m : ℕ} (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U ∧ SmoothCKMonogenicOnNhd F₂ U ∧
        ∀ x : EuclideanPoint m, x ≠ 0 →
          F₁ (0, x) = (Real.exp (-euclideanNorm x) * euclideanNorm x ^ α / 2) • 1 ∧
          F₂ (0, x) = (Real.exp (-euclideanNorm x) * euclideanNorm x ^ (α - 1) / 2) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) x := sorry

/-- **[BDeSS04, §3]**, pp. 6–7: the CK extensions as series, near each `(0, x)`, `x ≠ 0`:
`F*(x₀, x) = e^{−|x|} ∑ₖ x₀ᵏ/k! |x|^{α−2k} (L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻)` and
`G*(x₀, x) = e^{−|x|} ∑ₖ x₀ᵏ/k! |x|^{α−2k} (L^{−,+}_{k,m,α}(x) P⁺ + L^{−,−}_{k,m,α}(x) P⁻)`, in `ℂ_m`. -/
theorem section_3_ck_series {m : ℕ} (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U ∧ SmoothCKMonogenicOnNhd F₂ U ∧
        (∀ x : EuclideanPoint m, x ≠ 0 → F₁ (0, x) = laguerreSeedRe m α x ∧ F₂ (0, x) = laguerreSeedIm m α x) ∧
        ∀ x : EuclideanSpace ℝ (Fin m), x ≠ 0 → ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun k : ℕ => (t ^ k / k.factorial) •
              (((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombC m α k x))
            (cliffordC m (F₁ (t, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (t, WithLp.ofLp x))) ∧
          HasSum (fun k : ℕ => (t ^ k / k.factorial) •
              (((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombNegC m α k x))
            (cliffordC m (F₁ (t, WithLp.ofLp x)) - Complex.I • cliffordC m (F₂ (t, WithLp.ofLp x))) := sorry

/-- **[BDeSS04, §3]**, p. 7: **the recurrence relation**
`L_{k+1} = |x| x L_k − (α − 2k) x L_k + x² ∂L_k`, `L_k = L^{+,+}_{k,m,α} P⁺ + L^{+,−}_{k,m,α} P⁻`, `x ≠ 0`. -/
theorem section_3_recurrence {m : ℕ} (α : ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreCombC m α (k + 1) x =
      (‖x‖ : ℂ) • cliffordCoordMul (cliffordVecCL m x) (laguerreCombC m α k x) -
        ((α - 2 * k : ℝ) : ℂ) • cliffordCoordMul (cliffordVecCL m x) (laguerreCombC m α k x) +
        cliffordCoordMul (cliffordCoordMul (cliffordVecCL m x) (cliffordVecCL m x)) (diracC m (laguerreCombC m α k) x) := sorry

/-- **[BDeSS04, §3]**, p. 7: `L^{+,+}_{0,m,α} = 1` and `L^{+,−}_{0,m,α} = 0`. -/
theorem section_3_initial (m : ℕ) (α : ℝ) : laguerreCliffordPP m α 0 = 1 ∧ laguerreCliffordPM m α 0 = 0 := sorry

/-- **[BDeSS04, §3]**, p. 7: `L^{+,+}_{1,m,α} = i x² + ((1 − m)/2 − α) x`, `L^{+,−}_{1,m,α} = ((m − 1)/2) x`. -/
theorem section_3_first (m : ℕ) (α : ℝ) :
    laguerreCliffordPP m α 1 = C Complex.I * X ^ 2 + C (((1 - m) / 2 - α : ℂ)) * X ∧
      laguerreCliffordPM m α 1 = C (((m - 1) / 2 : ℂ)) * X := sorry

/-- **[BDeSS04, §3]**, p. 7: `L^{+,+}_{2,m,α} = −x⁴ + i(−2α − m + 1)x³ + (α(α − 2) + 1/2 − m/2 + mα)x²`,
`L^{+,−}_{2,m,α} = ((m − 1)/2) x²`. -/
theorem section_3_second (m : ℕ) (α : ℝ) :
    laguerreCliffordPP m α 2 = -X ^ 4 + C ((Complex.I * (-2 * α - m + 1) : ℂ)) * X ^ 3 +
        C ((α * (α - 2) + 1 / 2 - m / 2 + m * α : ℂ)) * X ^ 2 ∧
      laguerreCliffordPM m α 2 = C (((m - 1) / 2 : ℂ)) * X ^ 2 := sorry

/-- **[BDeSS04, §3]**, p. 7: `L^{+,+}_{3,m,α}` and `L^{+,−}_{3,m,α}`, as printed. -/
theorem section_3_third (m : ℕ) (α : ℝ) :
    laguerreCliffordPP m α 3 = -C Complex.I * X ^ 6 + C ((3 * α + 3 * (m / 2) - 3 / 2 : ℂ)) * X ^ 5 +
        C ((Complex.I * (α * (α - 2) + 3 * m * α - 5 / 2 * m + 2 + 2 * α ^ 2 - 4 * α + m ^ 2 / 2) : ℂ)) * X ^ 4 +
        C ((-α * (α - 2) * (α - 4) - 3 / 2 * m * α ^ 2 + 4 * m * α + 5 / 2 * α - 2 * m + 3 / 2 -
          3 / 2 * α ^ 2 - m ^ 2 * α / 2 + m ^ 2 / 2 : ℂ)) * X ^ 3 ∧
      laguerreCliffordPM m α 3 = C (((1 - m) / 2 : ℂ)) * X ^ 5 +
        C ((Complex.I * (-(3 / 2) * m + 1 - α + m * α + m ^ 2 / 2) : ℂ)) * X ^ 4 +
        C ((-2 * m * α + 2 * m + 3 / 2 * α - α ^ 2 / 2 - 3 / 2 + m * α ^ 2 / 2 + m ^ 2 * α / 2 -
          m ^ 2 / 2 : ℂ)) * X ^ 3 := sorry

/-- **[BDeSS04, §3]**, p. 7: `L^{+,+}_{k,m,α}` is a polynomial of degree `2k` in `x`. -/
theorem section_3_degree_pp (m : ℕ) (α : ℝ) (k : ℕ) : (laguerreCliffordPP m α k).natDegree = 2 * k := sorry

/-- **[BDeSS04, §3]**, p. 7: `L^{+,−}_{k,m,α}` has the alternating degree `2k − 1` (odd `k`) and
`2k − 2` (even `k ≥ 2`), `m ≠ 1`. -/
theorem section_3_degree_pm {m : ℕ} (hm : m ≠ 1) (α : ℝ) (j : ℕ) :
    (laguerreCliffordPM m α (2 * j + 1)).natDegree = 2 * (2 * j + 1) - 1 ∧
      (laguerreCliffordPM m α (2 * j + 2)).natDegree = 2 * (2 * j + 2) - 2 := sorry

/-- **[BDeSS04, (3)]**, p. 7: for `x ≠ 0`,
`L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻ = (−1)ᵏ e^{|x|} |x|^{2k−α} ∂ᵏ(e^{−|x|} |x|^α P⁺)`. -/
theorem formula_3 {m : ℕ} (α : ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreCombC m α k x = ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) •
      (diracC m)^[k] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisidePos m y) x := sorry

/-- **[BDeSS04, §3]**, p. 7: the similar formula for the polynomials `L^{−,±}_{k,m,α}` of
`G = e^{−|x|}|x|^α P⁻`. -/
theorem section_3_rodrigues_neg {m : ℕ} (α : ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreCombNegC m α k x = ((-1 : ℂ) ^ k * ((Real.exp ‖x‖ * ‖x‖ ^ (2 * k - α) : ℝ) : ℂ)) •
      (diracC m)^[k] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ α : ℝ) : ℂ) • heavisideNeg m y) x := sorry

/-- **[BDeSS04, §3]**, p. 8: `L^{−,+}_{k,m,α}` and `L^{−,−}_{k,m,α}` are the complex conjugates of
`L^{+,−}_{k,m,α}` and `L^{+,+}_{k,m,α}`. -/
theorem section_3_conjugates (m : ℕ) (α : ℝ) (k : ℕ) :
    laguerreCliffordMP m α k = (laguerreCliffordPM m α k).map (starRingEnd ℂ) ∧
      laguerreCliffordMM m α k = (laguerreCliffordPP m α k).map (starRingEnd ℂ) := sorry

/-- **[BDeSS04, Proposition]**, p. 8: for `α > −m` and `2k < l`,
`∫ L̄^{+,+}_{k,m,α+2k}(x) (L^{+,+}_{l,m,α+2l}(x) P⁺ + L^{+,−}_{l,m,α+2l}(x) P⁻) |x|^α e^{−|x|} dV(x) = 0`. -/
theorem proposition {m : ℕ} (hm : 2 ≤ m) {k l : ℕ} (hkl : 2 * k < l) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : EuclideanSpace ℝ (Fin m), cliffordCoordMul (cliffordDagger m (clPolyEval m (laguerreCliffordPP m (α + 2 * k) k) x))
      (((‖x‖ ^ α * Real.exp (-‖x‖) : ℝ) : ℂ) • laguerreCombC m (α + 2 * l) l x) = 0 := sorry

/-- **[BDeSS04, (4)]**, p. 8: for `α > −m` and `t < l`,
`∫ xᵗ (L^{+,+}_{l,m,α+2l} P⁺ + L^{+,−}_{l,m,α+2l} P⁻)(x) |x|^α e^{−|x|} dV(x) = 0`. -/
theorem formula_4 {m : ℕ} (hm : 2 ≤ m) {l t : ℕ} (ht : t < l) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : EuclideanSpace ℝ (Fin m), cliffordCoordMul (vecPowC m x t)
      (((‖x‖ ^ α * Real.exp (-‖x‖) : ℝ) : ℂ) • laguerreCombC m (α + 2 * l) l x) = 0 := sorry

/-- **[BDeSS04, §3]**, p. 8: the integral (4) converges for `α > −m − t`. -/
theorem section_3_converges {m : ℕ} (hm : 0 < m) (l t : ℕ) {α : ℝ} (hα : -(m : ℝ) - t < α) :
    Integrable fun x : EuclideanSpace ℝ (Fin m) => cliffordCoordMul (vecPowC m x t)
      (((‖x‖ ^ α * Real.exp (-‖x‖) : ℝ) : ℂ) • laguerreCombC m (α + 2 * l) l x) := sorry

/-- **[BDeSS04, §3]**, p. 8: off the origin `L^{+,+}_{l,m,α} P⁺ + L^{+,−}_{l,m,α} P⁻` takes the axial
form `A(r) + B(r) ω`, `A`, `B` polynomials of degree `≤ 2l` in `r` with complex coefficients. -/
theorem section_3_axial {m : ℕ} (α : ℝ) (l : ℕ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreCombC m α l x = axialC m ((laguerreAxialPair m α (1, 0) l).1.eval (‖x‖ : ℂ))
      ((laguerreAxialPair m α (1, 0) l).2.eval (‖x‖ : ℂ)) x := sorry

/-- **[BDeSS04, §3]**, p. 8: `A_{m−1} = 2π^{m/2}/Γ(m/2)`, the area of `S^{m−1}`. -/
theorem section_3_sphere_area (m : ℕ) : sphereArea m = 2 * Real.sqrt Real.pi ^ m / Real.Gamma (m / 2) := sorry

/-- **[BDeSS04, §3]**, p. 8: `∫_{S^{m−1}} ω dS(ω) = 0`, the vector part of an axial function integrating
to `0`: `∫ (f(|x|) P⁺ + g(|x|) P⁻) dV = (A_{m−1}/2) ∫₀^∞ r^{m−1}(f + g) dr`. -/
theorem section_3_spherical {m : ℕ} (hm : 0 < m) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun r : ℝ => r ^ (m - 1) • f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ => r ^ (m - 1) • g r) (Ioi 0)) :
    ∫ x : EuclideanSpace ℝ (Fin m), axialFunC m f g x =
      ((sphereArea m / 2 : ℝ) * ∫ r in Ioi (0 : ℝ), (r ^ (m - 1) : ℝ) * (f r + g r)) • cliffordC m 1 := sorry

/-! ## §4: the Clifford–Laguerre wavelets (pp. 9–12) -/

/-- **[BDeSS04, §4]**, p. 9: `ψ_{l,m,α} = (L^{+,+}_{l,m,α+2l} P⁺ + L^{+,−}_{l,m,α+2l} P⁻)|x|^α e^{−|x|}
= (−1)ˡ ∂ˡ(e^{−|x|}|x|^{α+2l} P⁺)`, `x ≠ 0`. -/
theorem section_4_wavelet {m : ℕ} (l : ℕ) (α : ℝ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    laguerreWaveletC m l α x = (-1 : ℂ) ^ l •
      (diracC m)^[l] (fun y => ((Real.exp (-‖y‖) * ‖y‖ ^ (α + 2 * l) : ℝ) : ℂ) • heavisidePos m y) x := sorry

/-- **[BDeSS04, §4]**, p. 9: for `α > −m` the wavelets are `L¹`-functions. -/
theorem section_4_integrable {m : ℕ} (hm : 0 < m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) :
    Integrable (laguerreWaveletC m l α) := sorry

/-- **[BDeSS04, §4]**, p. 9: for `α > −m` and `0 < l` the wavelets have zero momentum. -/
theorem section_4_zero_momentum {m : ℕ} (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : EuclideanSpace ℝ (Fin m), laguerreWaveletC m l α x = 0 := sorry

/-- **[BDeSS04, §4]**, p. 9: for `α > −m/2` the wavelets are `L²`-functions. -/
theorem section_4_square_integrable {m : ℕ} (hm : 0 < m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    MemLp (laguerreWaveletC m l α) 2 := sorry

/-- **[BDeSS04, §4]**, p. 9: the vanishing moments `∫ xʲ ψ_{l,m,α}(x) dV(x) = 0`, `j = 0, …, l − 1`. -/
theorem section_4_moments {m : ℕ} (hm : 2 ≤ m) {l j : ℕ} (hj : j < l) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ x : EuclideanSpace ℝ (Fin m), cliffordCoordMul (vecPowC m x j) (laguerreWaveletC m l α x) = 0 := sorry

/-- **[BDeSS04, §4]**, p. 9: the Fourier transform
`𝓕(ψ_{l,m,α})(u) = (−i)ˡ uˡ 𝓕(e^{−|x|}|x|^{α+2l} P⁺)(u)`, `α > −m`. -/
theorem section_4_fourier {m : ℕ} (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α)
    (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (laguerreWaveletC m l α) u = (-Complex.I) ^ l • cliffordCoordMul (vecPowC m u l)
      (cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ (α + 2 * l) : ℝ) : ℂ) • heavisidePos m x) u) := sorry

/-- **[BDeSS04, (5)]**, p. 9: `P⁺(x) = ½(1 + i x/|x|)`, the Clifford–Heaviside function in the
definition of `𝓕(e^{−|x|}|x|^{α+2l} P⁺)`. -/
theorem formula_5 {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    heavisidePos m x = (1 / 2 : ℂ) • cliffordC m 1 + (Complex.I / (2 * ‖x‖) : ℂ) • cliffordVecCL m x := sorry

/-- **[BDeSS04, §4]**, p. 11: `C_k^λ(−x) = (−1)ᵏ C_k^λ(x)`. -/
theorem section_4_gegenbauer_parity (μ : ℝ) (k : ℕ) (t : ℝ) :
    (gegenbauerPolynomial μ k).eval (-t) = (-1) ^ k * (gegenbauerPolynomial μ k).eval t := sorry

/-- **[BDeSS04, (6)]**, p. 9: in spherical coordinates `x = rω`, `u = ρξ`,
`𝓕(e^{−|x|}|x|^β P⁺)(u) = ½ ∫₀^∞ e^{−r} r^{β+m−1} ∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} dS(ω) dr
  + (i/2) ∫₀^∞ e^{−r} r^{β+m−1} ∫_{S^{m−1}} e^{−irρ⟨ω, ξ⟩} ω dS(ω) dr`, `β = α + 2l > −m`. -/
theorem formula_6 {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) (ρ : ℝ) (ξ : unitSphere m) :
    cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x)
        (ρ • (ξ : EuclideanSpace ℝ (Fin m))) =
      ((1 / 2 : ℂ) * ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) *
          ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ *
            ⟪(ω : EuclideanSpace ℝ (Fin m)), (ξ : EuclideanSpace ℝ (Fin m))⟫))) ∂sphereMeasure m) •
          cliffordC m 1 +
        (Complex.I / 2) • ∫ r in Ioi (0 : ℝ), ((Real.exp (-r) * r ^ (β + m - 1) : ℝ) : ℂ) •
          ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ *
            ⟪(ω : EuclideanSpace ℝ (Fin m)), (ξ : EuclideanSpace ℝ (Fin m))⟫))) •
              cliffordVecCL m (ω : EuclideanSpace ℝ (Fin m)) ∂sphereMeasure m := sorry

/-- **[BDeSS04, §4]**, p. 9, citing Stein–Weiss:
`∫_{S^{m−1}} exp(−irρ⟨ω, ξ⟩) dS(ω) = (2π)^{m/2} J_{m/2−1}(rρ)/(r^{m/2−1} ρ^{m/2−1})`, `r, ρ > 0`. -/
theorem section_4_sphere_scalar {m : ℕ} (hm : 0 < m) (ξ : unitSphere m) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ *
        ⟪(ω : EuclideanSpace ℝ (Fin m)), (ξ : EuclideanSpace ℝ (Fin m))⟫))) ∂sphereMeasure m =
      (((2 * π) ^ ((m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (r * ρ) /
        (r ^ ((m : ℝ) / 2 - 1) * ρ ^ ((m : ℝ) / 2 - 1)) : ℝ) : ℂ) := sorry

/-- **[BDeSS04, §4]**, p. 10, corrected (see `sphere_vector_printed`):
`∫_{S^{m−1}} exp(−irρ⟨ω, ξ⟩) ω dS(ω) = −i (2π)^{m/2} ξ ρ^{1−m/2} r^{1−m/2} J_{m/2}(ρr)`, `r, ρ > 0`. -/
theorem section_4_sphere_vector {m : ℕ} (hm : 0 < m) (ξ : unitSphere m) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : unitSphere m, Complex.exp (-(Complex.I * (r * ρ *
        ⟪(ω : EuclideanSpace ℝ (Fin m)), (ξ : EuclideanSpace ℝ (Fin m))⟫))) •
          cliffordVecCL m (ω : EuclideanSpace ℝ (Fin m)) ∂sphereMeasure m =
      (-Complex.I * ((2 * π) ^ ((m : ℝ) / 2) * ρ ^ (1 - (m : ℝ) / 2) * r ^ (1 - (m : ℝ) / 2) *
        besselJ ((m : ℝ) / 2) (ρ * r) : ℝ)) • cliffordVecCL m (ξ : EuclideanSpace ℝ (Fin m)) := sorry

/-- **[BDeSS04, §4]**, pp. 9–10: the two terms of (6), `𝓕(e^{−|x|}|x|^β P⁺)(ρξ) = A(ρ) + B(ρ) ξ` with
`A(ρ) = ((2π)^{m/2}/2) ρ^{1−m/2} ∫₀^∞ e^{−r} r^{β+m/2} J_{m/2−1}(rρ) dr` and
`B(ρ) = ((2π)^{m/2}/2) ρ^{1−m/2} ∫₀^∞ e^{−r} r^{β+m/2} J_{m/2}(ρr) dr`, `ρ > 0`. -/
theorem section_4_terms {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : -(m : ℝ) < β) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere m) :
    cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ β : ℝ) : ℂ) • heavisidePos m x)
        (ρ • (ξ : EuclideanSpace ℝ (Fin m))) =
      (laguerreHatScalar m β ρ : ℂ) • cliffordC m 1 +
        (laguerreHatVector m β ρ : ℂ) • cliffordVecCL m (ξ : EuclideanSpace ℝ (Fin m)) := sorry

/-- **[BDeSS04, §4]**, pp. 10–11, citing Ditkin–Prudnikov: for `ρ > 0`, `ν ≥ −1/2` and `μ + ν > −1`,
`∫₀^∞ e^{−r} r^μ J_ν(ρr) dr = Γ(μ + ν + 1) (1 + ρ²)^{−(μ+1)/2} P_μ^{−ν}((1 + ρ²)^{−1/2})`. -/
theorem section_4_laplace_bessel {μ ν ρ : ℝ} (hν : -1 / 2 ≤ ν) (hμν : -1 < μ + ν) (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ μ * besselJ ν (ρ * r) =
      Real.Gamma (μ + ν + 1) * (1 + ρ ^ 2) ^ (-(μ + 1) / 2) * ferrersP μ (-ν) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := sorry

/-- **[BDeSS04, §4]**, p. 10: for `α > −m`,
`∫₀^∞ e^{−r} r^{α+2l+m/2} J_{m/2−1}(rρ) dr
= Γ(α + 2l + m) (1 + ρ²)^{−(α+2l+m/2+1)/2} P^{1−m/2}_{α+2l+m/2}((1 + ρ²)^{−1/2})`. -/
theorem section_4_laplace_first {m : ℕ} (hm : 1 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (α + 2 * l + m / 2) * besselJ (m / 2 - 1) (r * ρ) =
      Real.Gamma (α + 2 * l + m) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (1 - m / 2) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := sorry

/-- **[BDeSS04, §4]**, p. 11: for `α > −m`,
`∫₀^∞ e^{−r} r^{α+2l+m/2} J_{m/2}(ρr) dr
= Γ(α + 2l + m + 1) (1 + ρ²)^{−(α+2l+m/2+1)/2} P^{−m/2}_{α+2l+m/2}((1 + ρ²)^{−1/2})`. -/
theorem section_4_laplace_second (m l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (α + 2 * l + m / 2) * besselJ (m / 2) (ρ * r) =
      Real.Gamma (α + 2 * l + m + 1) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (-(m / 2)) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := sorry

/-- **[BDeSS04, §4]**, p. 10: the first term of (6) in Ferrers form, `α > −m`, `ρ > 0`,
`((2π)^{m/2}/2) Γ(α + 2l + m) ρ^{1−m/2}/(1 + ρ²)^{(α+2l+m/2+1)/2} P^{1−m/2}_{α+2l+m/2}((1 + ρ²)^{−1/2})`. -/
theorem section_4_first_term {m : ℕ} (hm : 1 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    laguerreHatScalar m (α + 2 * l) ρ = 2 ^ ((m : ℝ) / 2 - 1) * π ^ ((m : ℝ) / 2) * Real.Gamma (α + 2 * l + m) *
      ρ ^ (1 - (m : ℝ) / 2) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (1 - m / 2) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := sorry

/-- **[BDeSS04, §4]**, p. 11, corrected: the coefficient of `ξ` in the second term of (6), `α > −m`, `ρ > 0`,
`2^{m/2−1} π^{m/2} Γ(α + 2l + m + 1) ρ^{1−m/2}/(1 + ρ²)^{(α+2l+m/2+1)/2} P^{−m/2}_{α+2l+m/2}((1 + ρ²)^{−1/2})`. -/
theorem section_4_second_term {m : ℕ} (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    laguerreHatVector m (α + 2 * l) ρ = 2 ^ ((m : ℝ) / 2 - 1) * π ^ ((m : ℝ) / 2) * (α + 2 * l + m) *
      Real.Gamma (α + 2 * l + m) * ρ ^ (1 - (m : ℝ) / 2) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (-(m / 2)) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := sorry

/-- **[BDeSS04, §4]**, p. 10: the associated Legendre function of the first kind
`P_ν^μ(x) = (1/Γ(1 − μ)) ((1 + x)/(1 − x))^{μ/2} F(−ν, ν + 1; 1 − μ; (1 − x)/2)`, `−1 < x < 1`. -/
theorem section_4_ferrers (ν μ x : ℝ) :
    ferrersP ν μ x = 1 / Real.Gamma (1 - μ) * ((1 + x) / (1 - x)) ^ (μ / 2) *
      ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) ((1 - x) / 2) := sorry

/-- **[BDeSS04, §4]**, p. 10: the hypergeometric function
`F(a, b; c; z) = Γ(c)/(Γ(a)Γ(b)) ∑ₙ Γ(a + n)Γ(b + n)/Γ(c + n) zⁿ/n!` is `₂F₁(a, b; c; z)` for `a`, `b`, `c`
not nonpositive integers. -/
theorem section_4_hypergeometric {a b c : ℝ} (ha : ∀ n : ℕ, (n : ℝ) ≠ -a) (hb : ∀ n : ℕ, (n : ℝ) ≠ -b)
    (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) (z : ℝ) :
    gammaHypergeometric a b c z = ordinaryHypergeometric a b c z := sorry

/-- **[BDeSS04, (7)]**, p. 11, corrected (see `formula_7_printed`): for `m ≥ 2`, `α > −m` and `u ≠ 0`,
`𝓕(ψ_{l,m,α})(u) = (−i)ˡ 2^{m/2−1} Γ(α + 2l + m) |u|^{1−m/2}/(1 + |u|²)^{(α+2l+m/2+1)/2} uˡ
  {π^{m/2} P^{1−m/2}_{α+2l+m/2}((1 + |u|²)^{−1/2})
    + π^{m/2} (α + 2l + m) (u/|u|) P^{−m/2}_{α+2l+m/2}((1 + |u|²)^{−1/2})}`. -/
theorem formula_7 {m : ℕ} (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ≠ 0) :
    cliffordHat (laguerreWaveletC m l α) u =
      (-Complex.I) ^ l • ((2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (α + 2 * l + m) * ‖u‖ ^ (1 - (m : ℝ) / 2) /
          (1 + ‖u‖ ^ 2) ^ ((α + 2 * l + m / 2 + 1) / 2) : ℝ) : ℂ) •
        cliffordCoordMul (vecPowC m u l)
          (((π ^ ((m : ℝ) / 2) * ferrersP (α + 2 * l + m / 2) (1 - m / 2) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
              cliffordC m 1 +
            ((π ^ ((m : ℝ) / 2) * (α + 2 * l + m) *
              ferrersP (α + 2 * l + m / 2) (-(m / 2)) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
              cliffordVecCL m (‖u‖⁻¹ • u)) := sorry

/-! ## §5: the Clifford–Laguerre CWT (pp. 12–13) -/

/-- **[BDeSS04, §5]**, p. 12: the CLCWT `T_{l,m,α} f(a, b, s) = F_{l,m,α}(a, b, s) = ⟨ψ^{a,b,s}_{l,m,α}, f⟩
= ∫ (ψ^{a,b,s}_{l,m,α}(x))‾ f(x) dV(x)`. -/
theorem section_5_transform {m : ℕ} (l : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) :
    laguerreCWT m l α f a b s =
      ∫ x, cliffordPairingC m (cliffordSpinWaveletFamily (laguerreWaveletC m l α) a b s x) (f x) := sorry

/-- **[BDeSS04, §5]**, p. 12: the continuous family of wavelets
`ψ^{a,b,s}_{l,m,α}(x) = a^{−m/2} s ψ_{l,m,α}(s̄(x − b)s/a) s̄`. -/
theorem section_5_family {m : ℕ} (l : ℕ) (α : ℝ) (a : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordSpinWaveletFamily (laguerreWaveletC m l α) a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (laguerreWaveletC m l α (a⁻¹ • (spinSandwich s).symm (x - b))) := sorry

/-- **[BDeSS04, §5]**, p. 12: the commutation relation `L(s′) T_{l,m,α} f = T_{l,m,α}(L(s′) f)`, with
`L(s′)F(a, b, s) = s′ F(a, s̄′ b s′, s̄′ s)` and `L(s′)f(x) = s′ f(s̄′ x s′)`. -/
theorem section_5_commutation {m : ℕ} (l : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (s' : spinGroup (euclideanQuadraticForm m)) (a : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (s : spinGroup (euclideanQuadraticForm m)) :
    spinTransformRep m s' (cliffordSpinWaveletTransform (laguerreWaveletC m l α) f) a b s =
      cliffordSpinWaveletTransform (laguerreWaveletC m l α) (spinSignalRep m s' f) a b s := sorry

/-- **[BDeSS04, §5]**, p. 12: `𝓕(ψ_{l,m,α}) (𝓕(ψ_{l,m,α}))‾` is real valued. -/
theorem section_5_real {m : ℕ} (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) (u : EuclideanSpace ℝ (Fin m)) :
    ∃ c : ℝ, cliffordCoordMul (cliffordHat (laguerreWaveletC m l α) u)
      (cliffordDagger m (cliffordHat (laguerreWaveletC m l α) u)) = (c : ℂ) • cliffordC m 1 := sorry

/-- **[BDeSS04, §5]**, p. 12: the admissibility condition
`∫ 𝓕(ψ_{l,m,α})(u) (𝓕(ψ_{l,m,α}))‾(u) dV(u)/|u|ᵐ = C_{l,m,α}`, `C_{l,m,α} = ∫ |𝓕ψ_{l,m,α}|²/|u|ᵐ`. -/
theorem section_5_admissibility {m : ℕ} (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) :
    ∫ u : EuclideanSpace ℝ (Fin m), (‖u‖ ^ m)⁻¹ • cliffordCoordMul (cliffordHat (laguerreWaveletC m l α) u)
        (cliffordDagger m (cliffordHat (laguerreWaveletC m l α) u)) =
      (laguerreAdmissibility m l α : ℂ) • cliffordC m 1 := sorry

/-- **[BDeSS04, §5]**, p. 12: for `α > −m/2` and `l > 0` the Clifford–Laguerre wavelets are admissible:
`ψ_{l,m,α} ∈ L¹`, `𝓕ψ (𝓕ψ)‾` is real valued and `|𝓕ψ|²/|u|ᵐ` is integrable. -/
theorem section_5_admissible {m : ℕ} (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    CliffordHatAdmissible (laguerreWaveletC m l α) := sorry

/-- **[BDeSS04, §5]**, p. 12: the Parseval formula `⟨f, g⟩ = [F_{l,m,α}, G_{l,m,α}]` with
`[F, G] = C_{l,m,α}^{−1} ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ F(a, b, s)‾ G(a, b, s) da/a^{m+1} dV(b) ds`, for Schwartz
signals, `α > −m/2`, `l > 0`. -/
theorem section_5_parseval {m : ℕ} (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordSpinWaveletBracket m (laguerreAdmissibility m l α) (laguerreCWT m l α f) (laguerreCWT m l α g) =
      ∫ x, cliffordPairingC m (f x) (g x) := sorry

/-- **[BDeSS04, §5]**, p. 12: the CLCWT is an isometry into the weighted `L²` on `ℝ₊ × ℝᵐ × Spin(m)`,
`∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ |F_{l,m,α}(a, b, s)|² da/a^{m+1} dV(b) ds = C_{l,m,α} ∫ |f|²`, Schwartz `f`. -/
theorem section_5_isometry {m : ℕ} (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    ∫⁻ s, (∫⁻ b, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal ((a ^ (m + 1))⁻¹ * ‖laguerreCWT m l α f a b s‖ ^ 2))
        ∂spinHaar m =
      ENNReal.ofReal (laguerreAdmissibility m l α * ∫ x, ‖f x‖ ^ 2) := sorry

/-- **[BDeSS04, §5]**, p. 13, corrected (see `constant_printed`): for `l > 0` and `α > −m/2`,
`C_{l,m,α} = 2^{m−2} Γ(α + 2l + m)² {π^m ∫ |u|^{2l+2−m}(1 + |u|²)^{−(2α+4l+m+2)/2}
  (P^{1−m/2}_{α+2l+m/2}((1 + |u|²)^{−1/2}))² dV(u)/|u|ᵐ + π^m (α + 2l + m)² ∫ (… P^{−m/2} …)² dV(u)/|u|ᵐ}`. -/
theorem section_5_constant {m : ℕ} (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    laguerreAdmissibility m l α = 2 ^ (m - 2) * Real.Gamma (α + 2 * l + m) ^ 2 *
      (π ^ m * (∫ u : EuclideanSpace ℝ (Fin m), laguerreFerrersIntegrand m l α (1 - m / 2) ‖u‖) +
        π ^ m * (α + 2 * l + m) ^ 2 *
          ∫ u : EuclideanSpace ℝ (Fin m), laguerreFerrersIntegrand m l α (-(m / 2)) ‖u‖) := sorry

/-- **[BDeSS04, §5]**, p. 13: in spherical coordinates `u = ρξ`,
`∫_{ℝᵐ} |u|^{2l+2−m}(1 + |u|²)^{−(2α+4l+m+2)/2} (P^μ_{α+2l+m/2}((1 + |u|²)^{−1/2}))² dV(u)/|u|ᵐ
= A_{m−1} ∫₀^∞ ρ^{2l−m+1}(1 + ρ²)^{−(2α+4l+m+2)/2} (P^μ_{α+2l+m/2}((1 + ρ²)^{−1/2}))² dρ`. -/
theorem section_5_spherical {m : ℕ} (hm : 0 < m) (l : ℕ) (α μ : ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin m), laguerreFerrersIntegrand m l α μ ‖u‖ =
      sphereArea m * ∫ ρ in Ioi (0 : ℝ), laguerreFerrersRadial m l α μ ρ := sorry

/-- **[BDeSS04, §5]**, p. 13, citing Magnus–Oberhettinger–Soni: for `μ ≠ 1, 2, 3, …`, `P_ν^μ(x)` behaves
near the singular point `+1` like `2^{μ/2}(1 − x)^{−μ/2}/Γ(1 − μ)`. -/
theorem section_5_near_one (ν : ℝ) {μ : ℝ} (hμ : ∀ n : ℕ, (n : ℝ) ≠ -(1 - μ)) :
    Tendsto (fun x => ferrersP ν μ x / (2 ^ (μ / 2) * (1 - x) ^ (-μ / 2) / Real.Gamma (1 - μ)))
      (𝓝[<] 1) (𝓝 1) := sorry

/-- **[BDeSS04, §5]**, p. 13:
`P_ν^μ(0) = 2^μ π^{−1/2} cos(π(ν + μ)/2) Γ(1/2 + (ν + μ)/2)/Γ(1 + (ν − μ)/2)`, for `μ < 1` and
`ν + μ ≠ −1, −3, −5, …`. -/
theorem section_5_value_zero (ν : ℝ) {μ : ℝ} (hμ : μ < 1) (hνμ : ∀ k : ℕ, ν + μ ≠ -(2 * k + 1)) :
    ferrersP ν μ 0 = 2 ^ μ * π ^ (-(1 / 2 : ℝ)) * Real.cos (π / 2 * (ν + μ)) *
      Real.Gamma (1 / 2 + (ν + μ) / 2) / Real.Gamma (1 + (ν - μ) / 2) := sorry

/-- **[BDeSS04, §5]**, p. 13: the two radial integrals are finite, `l > 0`, `α > −m/2`. -/
theorem section_5_radial_finite {m : ℕ} (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    IntegrableOn (laguerreFerrersRadial m l α (1 - m / 2)) (Ioi 0) ∧
      IntegrableOn (laguerreFerrersRadial m l α (-(m / 2))) (Ioi 0) := sorry

/-- **[BDeSS04, §5]**, p. 13: the admissibility constant `C_{l,m,α}` is finite, `l > 0`, `α > −m/2`. -/
theorem section_5_finite {m : ℕ} (hm : 2 ≤ m) {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(m : ℝ) / 2 < α) :
    Integrable fun u : EuclideanSpace ℝ (Fin m) => ‖cliffordHat (laguerreWaveletC m l α) u‖ ^ 2 / ‖u‖ ^ m := sorry

/-! ## Errata -/

/-- **[BDeSS04, §4]**, p. 10, **the Funk–Hecke theorem as printed fails**:
`∫_{S^{m−1}} f(⟨ω, ξ⟩) S_k(ω) dS(ω) = A_{m−1} S_k(ξ) ∫_{−1}^1 f(t)(1 − t²)^{(m−3)/2} P_k(t) dt` with the
area `A_{m−1}` of `S^{m−1}`: at `m = 3`, `k = 0`, `f = 1` the left side is `A₂ = 4π`, the right side `8π`
(the constant is the area `A_{m−2}` of `S^{m−2}`). -/
theorem funk_hecke_printed :
    ¬ ∀ (f : ℝ → ℝ) (ξ : unitSphere 3),
      ∫ ω : unitSphere 3, f ⟪(ω : EuclideanSpace ℝ (Fin 3)), ξ⟫ ∂sphereMeasure 3 =
        sphereArea 3 * ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2) := sorry

/-- **[BDeSS04, §4]**, p. 10, **the vector sphere integral as printed fails**:
`∫_{S^{m−1}} exp(−irρ⟨ω, ξ⟩) ω dS(ω) = −i A_{m−1} 2^{m/2−1} √π Γ((m − 1)/2) ξ ρ^{1−m/2} r^{1−m/2} J_{m/2}(ρr)`
is false at `m = 3` (the constant is `(2π)^{m/2}`, `section_4_sphere_vector`). -/
theorem sphere_vector_printed :
    ¬ ∀ (ξ : unitSphere 3) (r ρ : ℝ), 0 < r → 0 < ρ →
      ∫ ω : unitSphere 3, Complex.exp (-(Complex.I * (r * ρ *
          ⟪(ω : EuclideanSpace ℝ (Fin 3)), (ξ : EuclideanSpace ℝ (Fin 3))⟫))) •
          cliffordVecCL 3 (ω : EuclideanSpace ℝ (Fin 3)) ∂sphereMeasure 3 =
        (-Complex.I * (sphereArea 3 * 2 ^ ((3 : ℝ) / 2 - 1) * √π * Real.Gamma ((3 - 1) / 2) *
          ρ ^ (1 - (3 : ℝ) / 2) * r ^ (1 - (3 : ℝ) / 2) * besselJ ((3 : ℝ) / 2) (ρ * r) : ℝ)) •
          cliffordVecCL 3 (ξ : EuclideanSpace ℝ (Fin 3)) := sorry

/-- **[BDeSS04, (7)]**, p. 11, **(7) as printed fails**: with the second constant
`(√π/2) Γ((m − 1)/2)(α + 2l + m) A_{m−1}` for `π^{m/2}(α + 2l + m)`, (7) is false at `m = 3`, for every `l`
and `α > −3` (`formula_7`). -/
theorem formula_7_printed (l : ℕ) {α : ℝ} (hα : -3 < α) :
    ¬ ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 →
      cliffordHat (laguerreWaveletC 3 l α) u =
        (-Complex.I) ^ l • ((2 ^ ((3 : ℝ) / 2 - 1) * Real.Gamma (α + 2 * l + 3) * ‖u‖ ^ (1 - (3 : ℝ) / 2) /
            (1 + ‖u‖ ^ 2) ^ ((α + 2 * l + 3 / 2 + 1) / 2) : ℝ) : ℂ) •
          cliffordCoordMul (vecPowC 3 u l)
            (((π ^ ((3 : ℝ) / 2) * ferrersP (α + 2 * l + 3 / 2) (1 - 3 / 2) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
                cliffordC 3 1 +
              ((√π / 2 * Real.Gamma ((3 - 1) / 2) * (α + 2 * l + 3) * sphereArea 3 *
                ferrersP (α + 2 * l + 3 / 2) (-(3 / 2)) ((1 + ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) •
                cliffordVecCL 3 (‖u‖⁻¹ • u)) := sorry

/-- **[BDeSS04, §5]**, p. 13, **the admissibility constant as printed fails**: with the second constant
`(π/4)(Γ((m − 1)/2)(α + 2l + m) A_{m−1})²` for `π^m (α + 2l + m)²`, the formula for `C_{l,m,α}` is false at
`m = 3`, for every `l > 0` and `α > −3/2` (`section_5_constant`). -/
theorem constant_printed {l : ℕ} (hl : 0 < l) {α : ℝ} (hα : -(3 : ℝ) / 2 < α) :
    laguerreAdmissibility 3 l α ≠ 2 ^ (3 - 2) * Real.Gamma (α + 2 * l + 3) ^ 2 *
      (π ^ 3 * (∫ u : EuclideanSpace ℝ (Fin 3), laguerreFerrersIntegrand 3 l α (1 - 3 / 2) ‖u‖) +
        π / 4 * (Real.Gamma ((3 - 1) / 2) * (α + 2 * l + 3) * sphereArea 3) ^ 2 *
          ∫ u : EuclideanSpace ℝ (Fin 3), laguerreFerrersIntegrand 3 l α (-(3 / 2)) ‖u‖) := sorry

end CliffordAnalysis.Comparator.BDeSS04
