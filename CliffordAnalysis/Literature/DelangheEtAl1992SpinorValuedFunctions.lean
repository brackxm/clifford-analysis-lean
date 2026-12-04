/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality
public import CliffordAnalysis.CKSmooth.ExponentialPlaneWave
public import CliffordAnalysis.CKSmooth.GeneralizedTaylorFunctionBessel
public import CliffordAnalysis.CKSmooth.HermiteGenerating
public import CliffordAnalysis.Harmonic.SpinorForms.SpinorFormsCauchyMiddle
public import CliffordAnalysis.GeneralizedPower.IntegralPoles
public import CliffordAnalysis.Harmonic.MonogenicMeanValue
public import CliffordAnalysis.Harmonic.Riesz.RieszSymbol
public import ClassicalAnalysis.SpecialFunctions.GegenbauerHermiteLimit
public import CliffordAnalysis.Polynomial.SeparatelyMonogenic
public import CliffordAnalysis.Spherical.SurfaceFischer

/-!
# [DSS92]: Clifford Algebra and Spinor-Valued Functions, a selection

R. Delanghe, F. Sommen and V. Souček, *Clifford Algebra and Spinor-Valued Functions: A Function
Theory for the Dirac Operator*, Mathematics and Its Applications 53, Kluwer, 1992.

A selection of the book's results, each stated as the book states it and proved by one
declaration of the library: those the paper's headline theorems cite, namely the properties
(1), (3) and (4) of the fundamental solution and the mean value theorem of II.0.2.2, the
orthogonality of spherical monogenics and the Hilbert sum of II.1.3 (Theorems 1.3.1, 1.3.2 (iii)–(iv)
and 1.3.4), the Taylor expansion of II.1.6.3 (Theorem 1) and the CK Fischer decomposition of
III.2.2 (Theorem 2.2.3).  The book's other results the library proves keep their rows in
`references.md`.

The book's setting in Chapter II is `ℝ^{m+1}` with an orthonormal set `(e₀, …, e_m)` of type
`(0, m + 1)`, `x = ∑_{j=0}^m e_j x_j`, the Dirac operator `∂ₓ = ∑_{j=0}^m e_j ∂_{x_j}` (0.8),
p. 135, and `A_{m+1}` the area of `S^m`.  It is stated here in the library's model with `n = m + 1`:
`Cl_{0,m+1}`-valued functions on `EuclideanPoint (m + 1)`, the generators of index `0, …, m`;
`∂ₓ` is `smoothDirac` (`distributionalDirac` on distributions, `∂ₓ` on the right being
`smoothRightDirac`, `distributionalRightDirac`), `A_{m+1}` is `(sphereMeasure (m + 1)).real univ`,
the inner spherical monogenics `M⁺(k)` of degree `k` are `homogeneousMonogenicSubmodule (m + 1) k`
and the pairing `(f, g) = ∫_{S^m} f̄ g dΣ` of 1.3 is `sphereInner`.  In III.2.2 the book's
`ℝ^{m+1}` is the CK model `(x₀, x)`, `x ∈ ℝ^m`, with `Cl_{0,m}`-valued polynomials, `X^s_k P_k`
the CK extension of `x^s P_k` and `M⁺(m + 1; k; C)` the homogeneous CK-monogenics
`homogeneousCKMonogenicSubmodule m k`; there the library's `n` is the book's `m`.

Where the formal statement departs from the book:

* functions are `Cl_{0,m+1}`-valued with real scalars: the book's `V`-valued functions, `V` a
  spinor space or the complex Clifford algebra `C` (p. 133), are read in their Clifford-valued
  case, and its complex inner product `⟨f, g⟩ = [(f, g)]₀` of 1.3 (p. 160) is the real one;
* the kernel `E(x) = x̄/(A_{m+1}|x|^{m+1})` is `fundamentalSolution (m + 1)`, written
  `−x/(A_{m+1}|x|^{m+1})` since `x̄ = −x`; its distributions are real test functions paired with the
  locally integrable coordinates of `E`, `δ` being `φ ↦ φ(0) · 1` (`cliffordDelta`), for the book's
  left and right `C`-distributions on `D(ℝ^{m+1}; C)`; property (3) is in coordinates;
* "monogenic" is `C²` with `∂ₓ f = 0` on an open set (`CliffordContDiffOn 2`), every monogenic
  function being real-analytic (p. 148); `m ≥ 1` where the library needs `n = m + 1 ≥ 2`,
  the book's standing case (its `N` of p. 146 has the cases `m > 1` and `m = 1`);
* the outer spherical monogenic `Q_l ∈ M⁻(l)` of 1.3 is, on the sphere, `ω P_l` with
  `P_l ∈ M⁺(l)` (`polynomialPosition`); for `m ≥ 1` these are exactly the restrictions of
  `M⁻(l)` (`map_outerSphericalMonogenicSubmodule_sphereRestrictFunction`), and the projection
  `Q(k)` is the one onto them (`sphericalMonogenicPositionProjection`);
* Theorem 1.3.2 (iv) is stated in degree `k + 1` (in degree `0`, `M⁻(−1) = {0}`), on the sphere,
  as a sum and a disjointness, the book's sum being direct;
* Theorem 1.3.4's unique expansion `f = ∑ (P(k)f + Q(k)f)` is stated as the convergent expansion
  together with the Hilbert sum `L²(S^m) = ⨁̂ₖ (M⁺(k) ⊕ M⁻(k))`, which makes it unique; the book's
  two sums `∑ (P(k)f, P(k)g) + ∑ (Q(k)f, Q(k)g)` are one;
* in II.1.6.3, Theorem 1 is stated about any centre `y₀` of a ball `B(y₀, R)` in the domain, the
  book's `B(R)` being about `0`, with `P_k f` the Taylor term `D^k f(y₀)(x − y₀, …)/k!` rather than
  the book's kernel integral over a sphere `|y| = r < R`, and the series in coordinates; its normal
  convergence on `B((1 − ε)R)` is stated as locally uniform convergence on `B(y₀, R)`;
* Theorem 2.2.3 is stated for `m ≥ 1`, (i) as the span and the independence of the pieces, (ii) for
  the pieces `X^s M` and `X^t N` with `M`, `N` of different degrees, which for one total degree is
  the book's `s ≠ s'`;
* not restated: (2) of II.0.2.2 (analyticity); Theorem 1.3.2 (i)–(ii) and Corollary 1.3.3.

The section *Errata* states, for the book's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in the
sources lists them with the corrected forms.

This file is the reference key for the results of [DSS92] it states: `references.md` points here
for them and records how the book was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis.DSS92

/-! ### II.0.2.2: Cauchy's integral formula and its applications -/

/-- **[DSS92, II.0.2.2, (1)], p. 146**: `E(x) = x̄/(A_{m+1}|x|^{m+1})` is both a left and right
monogenic function in `ℝ^{m+1} ∖ {0}`. -/
theorem ii_0_2_2_property_1 (m : ℕ) :
    SmoothTwoSidedMonogenicOnNhd (fundamentalSolution (m + 1)) {0}ᶜ :=
  smoothTwoSidedMonogenicOnNhd_fundamentalSolution

/-- **[DSS92, II.0.2.2, (1)], p. 146**: `lim_{x → ∞} E(x) = 0`. -/
theorem ii_0_2_2_property_1_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (cliffordCoordinates (fundamentalSolution (m + 1))) (cocompact _) (𝓝 0) :=
  tendsto_cliffordCoordinates_fundamentalSolution_cocompact (by omega)

/-- **[DSS92, II.0.2.2, (3)], p. 146**: `E ∈ L¹_loc(ℝ^{m+1}; C)`. -/
theorem ii_0_2_2_property_3 (m : ℕ) :
    LocallyIntegrable (cliffordCoordinates (fundamentalSolution (m + 1))) :=
  locallyIntegrable_cliffordCoordinates_fundamentalSolution

/-- **[DSS92, II.0.2.2, (4)], p. 146**: considered as a left distribution, `∂ₓE = δ`. -/
theorem ii_0_2_2_property_4 (m : ℕ) :
    distributionalDirac (m + 1) (cliffordOfFun (fundamentalSolution (m + 1))) =
      cliffordDelta (m + 1) :=
  distributionalDirac_cliffordOfFun_fundamentalSolution (Nat.succ_pos m)

/-- **[DSS92, II.0.2.2, (4)], p. 146**: considered as a right distribution, `E∂ₓ = δ`. -/
theorem ii_0_2_2_property_4_right (m : ℕ) :
    distributionalRightDirac (m + 1) (cliffordOfFun (fundamentalSolution (m + 1))) =
      cliffordDelta (m + 1) :=
  distributionalRightDirac_cliffordOfFun_fundamentalSolution (Nat.succ_pos m)

/-- **[DSS92, II.0.2.2, Theorem 3], p. 149** (mean value theorem): for `f` monogenic in `Ω`, `x ∈ Ω`
and `R > 0` with `B̄(x, R) ⊂ Ω`, `f(x) = (m + 1)/(R^{m+1} A_{m+1}) ∫_{B(x,R)} f(y) dy`. -/
theorem ii_0_2_2_theorem_3 {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    {x : EuclideanPoint (m + 1)} {R : ℝ} (hR : 0 < R)
    (hB : ∀ y, euclideanNorm (y - x) ≤ R → y ∈ Ω) :
    f x = (((m + 1 : ℕ) : ℝ) / (R ^ (m + 1) * (sphereMeasure (m + 1)).real univ)) •
      cliffordIntegral ((euclideanBall x R).indicator f) :=
  eq_div_smul_cliffordIntegral_of_smoothDirac_eqOn_zero (by omega) hΩ hf hD hR hB

/-! ### II.1.3: the spherical Dirac operator on `L²(S^m)` -/

/-- **[DSS92, II.1.3, Theorem 1.3.1], p. 161**: for all `k, l ∈ ℕ`, `M⁺(k)` and `M⁻(l)` are
orthogonal: `(P_k, Q_l) = ∫_{S^m} P̄_k(ω) Q_l(ω) dΣ(ω) = 0`, with `Q_l = ω P_l` on the sphere. -/
theorem ii_1_3_theorem_1_3_1 {m k l : ℕ} {P Q : CliffordPolynomial (m + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (m + 1) k)
    (hQ : Q ∈ homogeneousMonogenicSubmodule (m + 1) l) :
    sphereInner (sphereRestrict (m + 1) P) (sphereRestrict (m + 1) (polynomialPosition Q)) = 0 :=
  sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero hP hQ

/-- **[DSS92, II.1.3, Theorem 1.3.2 (iii)], p. 162**: if `k ≠ l` then `(P_k, P_l) = 0`. -/
theorem ii_1_3_theorem_1_3_2_iii {m k l : ℕ} {P Q : CliffordPolynomial (m + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (m + 1) k)
    (hQ : Q ∈ homogeneousMonogenicSubmodule (m + 1) l) (hkl : k ≠ l) :
    sphereInner (sphereRestrict (m + 1) P) (sphereRestrict (m + 1) Q) = 0 :=
  sphereInner_homogeneousMonogenic_eq_zero_of_ne hP hQ hkl

/-- **[DSS92, II.1.3, Theorem 1.3.2 (iii)], p. 162**: if `k ≠ l` then `(Q_k, Q_l) = 0`, with
`Q_k = ω P_k`, `Q_l = ω P_l` on the sphere. -/
theorem ii_1_3_theorem_1_3_2_iii_outer {m k l : ℕ} {P Q : CliffordPolynomial (m + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (m + 1) k)
    (hQ : Q ∈ homogeneousMonogenicSubmodule (m + 1) l) (hkl : k ≠ l) :
    sphereInner (sphereRestrict (m + 1) (polynomialPosition P))
      (sphereRestrict (m + 1) (polynomialPosition Q)) = 0 := by
  simpa only [polynomialPositionPower_succ, polynomialPositionPower_zero] using
    sphereInner_polynomialPositionPower_eq_zero_of_ne hP hQ hkl 1 1

/-- **[DSS92, II.1.3, Theorem 1.3.2 (iv)], p. 162**: `H(k + 1) = M⁺(k + 1) ⊕ M⁻(k)` on the sphere,
the spherical harmonics of degree `k + 1` being the direct sum of the restrictions of the inner
spherical monogenics of order `k + 1` and of the outer ones of order `k`. -/
theorem ii_1_3_theorem_1_3_2_iv {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (homogeneousHarmonicSubmodule (m + 1) (k + 1)).map (sphereRestrict (m + 1)) =
        sphericalMonogenicSubmodule (m + 1) (k + 1) ⊔
          (outerSphericalMonogenicSubmodule (m + 1) k).map (sphereRestrictFunction (m + 1)) ∧
      Disjoint (sphericalMonogenicSubmodule (m + 1) (k + 1))
        ((outerSphericalMonogenicSubmodule (m + 1) k).map (sphereRestrictFunction (m + 1))) :=
  map_homogeneousHarmonicSubmodule_sphereRestrict (by omega) k

/-- **[DSS92, II.1.3, Theorem 1.3.4], p. 165**: `L²(S^m) = ⨁̂ₖ M(k)`, `M(k) = M⁺(k) ⊕ M⁻(k)`, so the
sequences `(P(k)f)`, `(Q(k)f)` of an expansion of `f` are unique. -/
theorem ii_1_3_theorem_1_3_4_isHilbertSum (m : ℕ) :
    IsHilbertSum ℝ (fun k => sphericalMonogenicPairL2 (m + 1) k)
      fun k => (sphericalMonogenicPairL2 (m + 1) k).subtypeₗᵢ :=
  sphericalMonogenicPairL2_isHilbertSum

/-- **[DSS92, II.1.3, Theorem 1.3.4], p. 165**: every `f ∈ L²(S^m)` is
`f = ∑_{k=0}^∞ (P(k)f + Q(k)f)`. -/
theorem ii_1_3_theorem_1_3_4 {m : ℕ} (f : CliffordSphereL2 (m + 1)) :
    HasSum (fun k => sphericalMonogenicProjection (m + 1) k f +
      sphericalMonogenicPositionProjection (m + 1) k f) f :=
  hasSum_sphericalMonogenicProjection_add f

/-- **[DSS92, II.1.3, Theorem 1.3.4], p. 165**: `‖f‖² = ∑_{k=0}^∞ (‖P(k)f‖² + ‖Q(k)f‖²)`. -/
theorem ii_1_3_theorem_1_3_4_parseval {m : ℕ} (f : CliffordSphereL2 (m + 1)) :
    HasSum (fun k => ‖sphericalMonogenicProjection (m + 1) k f‖ ^ 2 +
      ‖sphericalMonogenicPositionProjection (m + 1) k f‖ ^ 2) (‖f‖ ^ 2) :=
  hasSum_norm_sq_sphericalMonogenicProjection_add f

/-- **[DSS92, II.1.3, Theorem 1.3.4], pp. 165–166**:
`(f, g) = ∑_{k=0}^∞ (P(k)f, P(k)g) + ∑_{k=0}^∞ (Q(k)f, Q(k)g)`. -/
theorem ii_1_3_theorem_1_3_4_inner {m : ℕ} (f g : CliffordSphereL2 (m + 1)) :
    HasSum (fun k =>
        inner ℝ (sphericalMonogenicProjection (m + 1) k f)
            (sphericalMonogenicProjection (m + 1) k g) +
          inner ℝ (sphericalMonogenicPositionProjection (m + 1) k f)
            (sphericalMonogenicPositionProjection (m + 1) k g)) (inner ℝ f g) :=
  hasSum_inner_sphericalMonogenicProjection_add f g

/-! ### II.1.6.3: the Taylor expansion -/

/-- **[DSS92, II.1.6.3, Theorem 1], p. 187**: for `f` monogenic in a ball, each term `P_k f` of its
Taylor expansion is an inner spherical monogenic of order `k`, `P_k f ∈ M⁺(k)`. -/
theorem ii_1_6_3_theorem_1_terms {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    {y₀ : EuclideanSpace ℝ (Fin (m + 1))} (hy₀ : euclideanSpaceEquiv (m + 1) y₀ ∈ Ω) (k : ℕ) :
    ∃ P ∈ homogeneousMonogenicSubmodule (m + 1) k,
      cliffordPolynomialRealize (m + 1) P = cliffordTaylorTerm f y₀ k :=
  exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm (by omega) hΩ hf hD hy₀ k

/-- **[DSS92, II.1.6.3, Theorem 1], p. 187**: for `f` monogenic in `B(y₀, R)`,
`f(x) = ∑_{k=0}^∞ P_k f(x)` in `B(y₀, R)`. -/
theorem ii_1_6_3_theorem_1 {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    {y₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ}
    (hB : ball y₀ R ⊆ euclideanSpaceEquiv (m + 1) ⁻¹' Ω) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ ball y₀ R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀))
      (cliffordCoordinatesL2 f x) :=
  hasSum_cliffordTaylorTerm_of_ball_subset (by omega) hΩ hf hD hB hx

/-- **[DSS92, II.1.6.3, Theorem 1], p. 187**: the series `∑ P_k f` converges to `f` uniformly on
each compact subset of `B(y₀, R)`. -/
theorem ii_1_6_3_theorem_1_convergence {m : ℕ} (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    {y₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ}
    (hB : ball y₀ R ⊆ euclideanSpaceEquiv (m + 1) ⁻¹' Ω) :
    TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N,
        ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀))
      (cliffordCoordinatesL2 f) atTop (ball y₀ R) :=
  tendstoLocallyUniformlyOn_cliffordTaylorTerm (by omega) hΩ hf hD hB

/-! ### III.2.2: the Cauchy–Kowalewski extension of `x^s P_k` -/

/-- **[DSS92, III.2.2, Theorem 2.2.3 (i)], p. 315**: `M⁺(m + 1; k; C) = ⊕_{s=0}^k X^s_{k−s}
M⁺(m; k − s; C)`, the sum of the pieces. -/
theorem iii_2_2_theorem_2_2_3_i {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ⨆ s, ckPositionMonogenicPiece m k s = homogeneousCKMonogenicSubmodule m k :=
  iSup_ckPositionMonogenicPiece hm k

/-- **[DSS92, III.2.2, Theorem 2.2.3 (i)], p. 315**: the sum `⊕_{s=0}^k X^s_{k−s} M⁺(m; k − s; C)`
is direct. -/
theorem iii_2_2_theorem_2_2_3_i_direct {m : ℕ} (hm : 0 < m) (k : ℕ) :
    iSupIndep (ckPositionMonogenicPiece m k) :=
  ckPositionMonogenicPiece_iSupIndep hm k

/-- **[DSS92, III.2.2, Theorem 2.2.3 (ii)], p. 315**: the sum is orthogonal in `L²(S^m; C)`:
`X^s P_k ⊥ X^t P_l` on `S^m` for `P_k ∈ M⁺(m; k)`, `P_l ∈ M⁺(m; l)`, `k ≠ l`. -/
theorem iii_2_2_theorem_2_2_3_ii {m k l : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m l) (hQm : PolynomialMonogenic Q) (hkl : k ≠ l)
    (s t : ℕ) :
    ckSphereInner (ckRealize m (ckExtension (polynomialPositionPower s P)))
      (ckRealize m (ckExtension (polynomialPositionPower t Q))) = 0 :=
  ckSphereInner_ckExtension_polynomialPositionPower_eq_zero_of_ne hP hPm hQ hQm hkl s t

/-! ### Errata: the printed forms that fail -/

/-- **[DSS92, I.1.8.2 (1)], p. 67**, as printed: `Z⁺ ≅ 2ℝ = ℝ ⊕ ℝ` for `n = p + q` even and
`p − q ≡ 2 (mod 4)` fails for `p = 0`, `q = n ≡ 2 (mod 4)`: the centre `Z⁺ = ℝ ⊕ ℝ e_N` of
`R⁺_{0,n}`, the commutant of `R⁺_{0,n}` in `R_{0,n}`, has no idempotent besides `0` and `1`. -/
theorem i_1_8_2_printed {n : ℕ} (hn : n % 4 = 2) :
    ¬ ∃ z : EuclideanCliffordAlgebra n,
      (∀ y ∈ CliffordAlgebra.even (euclideanQuadraticForm n), Commute z y) ∧
        z * z = z ∧ z ≠ 0 ∧ z ≠ 1 :=
  not_exists_evenCentre_idempotent_of_mod_four_eq_two hn

/-- **[DSS92, II.0.2.3, Theorem 2], p. 150**, as printed: Painlevé's theorem with the vertical limits
`lim_{x₀ → 0±} f(x₀, x)` existing, agreeing and continuous fails for `m = 1`: `e^{−1/w⁴}`,
`w = x₀ + ix₁`, has them, yet extends to no monogenic function across `x₀ = 0`. -/
theorem ii_0_2_3_theorem_2_printed :
    ∃ F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1,
      SmoothCKMonogenicOnNhd F {p | p.1 ≠ 0} ∧
      (∀ x, Tendsto (fun t => ckCoordinates F (t, x)) (𝓝[≠] 0) (𝓝 (ckCoordinates F (0, x)))) ∧
      Continuous (fun x => ckCoordinates F (0, x)) ∧
      ¬ ∃ G : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1,
        SmoothCKMonogenicOnNhd G univ ∧ ∀ p : ℝ × EuclideanPoint 1, p.1 ≠ 0 → G p = F p :=
  exists_tendsto_vertical_not_smoothCKMonogenic

/-- **[DSS92, II.1.9.2], p. 202**, as printed: the single formula
`R_(p,w) f(x) = (px + w)/|px + w|^{m+1} f((wxw + |x|²pw)/|w + px|²)` is not the reflection `R_S` in
the sphere of radius `1/p` and centre `−w/p` for `p > 0`: at `x ≠ 0` with `px + w ≠ 0` its point
`(wxw + |x|²pw)/|w + px|²` is not the reflected point `−w/p + p^{−2}(x + w/p)/|x + w/p|²` of
`R_S`. -/
theorem ii_1_9_2_printed {m : ℕ} {p : ℝ} {w x : EuclideanPoint (m + 1)}
    (hw : ∑ k, w k ^ 2 = 1) (hp : 0 < p) (hx : x ≠ 0) (hy : p • x + w ≠ 0) :
    (euclideanNormSq (p • x + w))⁻¹ •
        (linearSubstMap (reflectionMatrix w) x + (p * euclideanNormSq x) • w) ≠
      -(p⁻¹ • w) + p⁻¹ ^ 2 • inversionMap (x - -(p⁻¹ • w)) :=
  printedSphericalReflectionPoint_ne hw hp hx hy

/-- **[DSS92, II.4, Lemma 4.4 (ii)], p. 260**, as printed: for `n = 1`, `s = k + ℓ + 3`, the factor
`S_{s,k,ℓ} = (ℓ − k − m₁ + 1 − s) x₂ (r₁² + r₂²) P₁^{(ℓ+m₂/2−1, k+m₁/2)}(t)
− (k − ℓ − m₂ + 1 − s) x₁ (r₁² + r₂²) P₁^{(ℓ+m₂/2, k+m₁/2−1)}(t)`, with
`(r₁² + r₂²) P₁^{(ℓ+m₂/2−1, k+m₁/2)}(t) = (ℓ + m₂/2) r₁² − (k + m₁/2 + 1) r₂²` and
`(r₁² + r₂²) P₁^{(ℓ+m₂/2, k+m₁/2−1)}(t) = (ℓ + m₂/2 + 1) r₁² − (k + m₁/2) r₂²`, does not give
`S_{s,k,ℓ} f ∈ M⁺(m; s)` (Theorem 4.5, p. 262) for `m₁ ≥ 1` and `f ∈ M⁺_{(k,ℓ)}`, `f ≠ 0`; the
blocks `x₁`, `x₂` are the coordinates in `S` and `T`, `m₁ = #S`, `m₂ = #T`. -/
theorem ii_4_lemma_4_4_ii_printed {n : ℕ} {S T : Finset (Fin n)} {k l : ℕ}
    {f : CliffordPolynomial n} (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hS : S.Nonempty) (hf : f ∈ separatelyMonogenicSubmodule S T k l) (hf0 : f ≠ 0) {s : ℕ}
    (hs : s = k + l + 3) :
    ((l : ℝ) - k - S.card + 1 - s) • blockPosition T
          (((l : ℝ) + T.card / 2) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2 + 1) • blockRadiusSqMul T f) -
        ((k : ℝ) - l - T.card + 1 - s) • blockPosition S
          (((l : ℝ) + T.card / 2 + 1) • blockRadiusSqMul S f -
            ((k : ℝ) + S.card / 2) • blockRadiusSqMul T f) ∉
      homogeneousMonogenicSubmodule n s :=
  codegreeThree_printed_not_mem hST hcov hS hf hf0 hs

/-- **[DSS92, II.5.1, proof of Theorem 5.1.1], p. 267**, as printed: the expansion, for an
indeterminate `α`, `∑ₗ α^{2l}/(2^{2l} l! Γ(l + k + p/2)) = Γ(p/2)(α/2)^{−k−p/2+1} J_{k+p/2−1}(α)`
fails at `α²`: with `J_ν(α) = ∑ₗ (−1)ˡ (α/2)^{2l+ν}/(l! Γ(l + ν + 1))`, the coefficients of
`α^{2l}` on the two sides are not equal for every `l`. -/
theorem ii_5_1_theorem_5_1_1_printed (k p : ℕ) :
    ¬ ∀ l : ℕ, 1 / (2 ^ (2 * l) * (l.factorial : ℝ) * Real.Gamma (l + k + p / 2)) =
      Real.Gamma (p / 2) * ((-1) ^ l / (2 ^ (2 * l) * (l.factorial : ℝ) *
        Real.Gamma (l + ((k : ℝ) + p / 2 - 1) + 1))) :=
  besselExpansion_coeff_ne_printed k

/-- **[DSS92, III.1.1.4], p. 288**, as printed: the recurrence for the leading coefficients of
`C^α_{n,m,0}`, odd `n`, with `(n − m − 1)`, fails at `n = 1`: it would make the leading coefficient
`a(2, m, α, 0)` of `C^α_2` equal to `−(2(α + 1) + (1 − m − 1)) a(1, m, α + 1, 0)`. -/
theorem iii_1_1_4_recurrence_printed {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 0 < m) :
    gegenbauerEvenCoeff α m 1 1 ≠
      -(2 * (α + 1) + ((1 : ℕ) - (m : ℝ) - 1)) * gegenbauerOddCoeff (α + 1) m 0 0 :=
  gegenbauerEvenCoeff_one_one_ne_printedRecurrence hα hm

/-- **[DSS92, III.1.1.4, Theorem 5 (i)], p. 294**, as printed: the factor `(−1)^p` of
`C^α_{2p,m,0} = 2^{2p}(α + p + 1)_p (−1)^p p! P_p^{(m/2−1, α)}(1 + 2x²)` is wrong at `p = 1`: it
changes the sign of the constant term `2(α + 2)m ≠ 0` of `C^α_2`. -/
theorem iii_1_1_4_theorem_5_printed {α : ℝ} (hα : -1 < α) {m : ℕ} (hm : 0 < m) :
    (-1 : ℝ) ^ 1 * gegenbauerEvenCoeff α m 1 0 ≠ gegenbauerEvenCoeff α m 1 0 :=
  gegenbauerEvenCoeff_one_zero_ne_printed hα hm

/-- **[DSS92, III.2.2, proof of Theorem 2.2.1], p. 313**, as printed: the equation
`(1 − t²)A'' − (2k + m)tA' − s(2k + s + m − 1)A = 0`, in `μ = (m − 1)/2 + k`, is not satisfied by
`A = C_1^μ` at `s = 1` unless `μ = 0` or `2μ + 1 = 0`. -/
theorem iii_2_2_theorem_2_2_1_printed {μ : ℝ} (hμ : μ ≠ 0) (hμ' : 2 * μ + 1 ≠ 0) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative
        (Polynomial.derivative (gegenbauerPolynomial μ 1)) -
      Polynomial.C (2 * μ + 1) * Polynomial.X * Polynomial.derivative (gegenbauerPolynomial μ 1) -
      Polynomial.C ((1 : ℝ) * (1 + 2 * μ)) * gegenbauerPolynomial μ 1 ≠ 0 :=
  gegenbauerPolynomial_one_not_printedEquation hμ hμ'

/-- **[DSS92, III.2.5], pp. 331–332**, as printed: the Laguerre form `(−2)^ℓ ℓ! L_ℓ` of the
Clifford–Hermite polynomial `H_{2ℓ,m,k}` fails at `ℓ = 1`, `k = 0`, `x = 0`: it gives `−m` for
`H_2(0) = m`. -/
theorem iii_2_5_printed {m : ℕ} (hm : 1 ≤ m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * 1) (CliffordPolynomial.ofClifford 1)) 0 ≠
      ((-2) ^ 1 * (1 : ℕ).factorial *
          (generalizedLaguerre ((0 : ℕ) + m / 2 - 1) 1).eval
              (euclideanNormSq (0 : EuclideanPoint m) / 2)) •
        cliffordPolynomialRealize m
          (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) 0 :=
  cliffordHermite_two_ne_printedLaguerre hm

/-- **[DSS92, III.1.2.4, Theorem 1], p. 309**, as printed:
`lim_{α → +∞} (−1/√(2α))ⁿ C^α_{n,m}(P_k)(x) = H_{n,m}(P_k)(x)`, with the argument `x` unrescaled, fails
at `n = 1`: in the radial form `C^α_1(P_k) = g_α(x) P_k`, `H_1(P_k) = h(x) P_k` (`N = m + 2k`), at
`t = 1` the left side tends to `+∞`, not to `h(1)`. -/
theorem iii_1_2_4_theorem_1_printed (m k : ℕ) :
    ¬ Tendsto (fun α : ℝ => (-1 / √(2 * α)) ^ 1 * (gegenbauerRadial α (m + 2 * k) 1).eval 1) atTop
      (𝓝 ((hermiteRadial (m + 2 * k) 1).eval 1)) :=
  not_tendsto_gegenbauerRadial_one_eval_one_printed (m + 2 * k)

/-- **[DSS92, III.1.2.4, Theorem 2 (i)], p. 309**, as printed:
`H_{2p,m,k}(x) = (−2)ᵖ (m/2 + k)_p ₁F₁(−p, m/2 + k; −x²/2)` fails at `p = 1`, `k = 0`, `x = 0`, where
`₁F₁(−1, m/2; 0) = 1`: it gives `(−2)¹ (m/2)₁ = −m` for `H_2(1)(0) = m`. -/
theorem iii_1_2_4_theorem_2_printed {m : ℕ} (hm : 1 ≤ m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * 1) (CliffordPolynomial.ofClifford 1)) 0 ≠
      ((-2) ^ 1 * (ascPochhammer ℝ 1).eval ((m : ℝ) / 2 + (0 : ℕ))) •
        cliffordPolynomialRealize m
          (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) 0 :=
  cliffordHermite_two_ne_printedHypergeometric hm

/-- **[DSS92, III.3.2], p. 335**, as printed: `σₗ = Res(σ_{m,k}(α), −2l − 1) = Res(σ_{m,k}(α),
2(k + l) + m)` fails: no number is both residues, here of
`σ(α) = B((2k + m − α)/2, (α + 1)/2)/2 = Γ((α+1)/2) Γ((2k + m − α)/2)/(2 Γ((2k + m + 1)/2))`, the
source's `σ_{m,k}` without its factor `1/A_{m+1}`. -/
theorem iii_3_2_printed (l k m : ℕ) (c : ℝ) :
    ¬ (Tendsto (fun α => (α + (2 * l + 1)) * betaHalf α (((m : ℝ) + 1) / 2 + k))
          (𝓝[≠] (-(2 * l + 1 : ℝ))) (𝓝 c) ∧
        Tendsto (fun α => (α - (2 * (k + l) + m)) * betaHalf α (((m : ℝ) + 1) / 2 + k))
          (𝓝[≠] (2 * (k + l) + m : ℝ)) (𝓝 c)) :=
  not_tendsto_mul_betaHalf_neg_and_upper l k m c

/-- **[DSS92, III.4.2], p. 339**, as printed: with
`𝓔_±(x₀, x, t) = ½(1 ∓ i t/|t|) e^{i⟨x, t⟩ ∓ x₀|t|}`, "(4.6) into the form
`Exp(x₀, x, t) = 𝓔₊(x₀, x, t) + 𝓔₋(x₀, x, t)`" fails, in `ℂ ⊗ Cl_{0,m}`, at every `x₀ ≠ 0`, `t ≠ 0`,
for (4.6) `Exp(x₀, x, t) = e^{i⟨x, t⟩}(ch(x₀|t|) − i (t/|t|) sh(x₀|t|))`. -/
theorem iii_4_2_printed {m : ℕ} {t : EuclideanPoint m} (ht : t ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (x : EuclideanPoint m) :
    (1 / 2 : ℂ) • Complex.exp (Complex.I * ((∑ j, x j * t j : ℝ) : ℂ) - x₀ * euclideanNorm t) •
          (1 - (Complex.I / euclideanNorm t) •
            ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm m) t)) +
        (1 / 2 : ℂ) • Complex.exp (Complex.I * ((∑ j, x j * t j : ℝ) : ℂ) + x₀ * euclideanNorm t) •
          (1 + (Complex.I / euclideanNorm t) •
            ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm m) t)) ≠
      Complex.exp (Complex.I * ((∑ j, x j * t j : ℝ) : ℂ)) •
        ((Real.cosh (x₀ * euclideanNorm t) : ℂ) • (1 : TensorProduct ℝ ℂ (EuclideanCliffordAlgebra m)) -
          (Complex.I / euclideanNorm t * Real.sinh (x₀ * euclideanNorm t)) •
            ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm m) t)) :=
  printedExpPlaneWaveHalves_add_ne ht hx₀ x

/-- **[DSS92, III.4.3, Theorem 4.3.3, (4.16)], p. 343**, as printed: the second recurrence
`C^±_α(Pₖ)(x) = (α + 1)⁻¹ ∂ₓ S^±_{α+1}(Pₖ)(x)` fails at `α = 0`, `P₀ = 1`, `m ≥ 1`, at every `x`
with `x₀ ≠ 0`. -/
theorem iii_4_3_theorem_4_3_3_printed {n : ℕ} (hn : 1 ≤ n) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0) :
    planeWaveIntegral n (fun z => z ^ ((0 : ℝ) : ℂ)) (sphereRestrictCoord n 1) p ≠
      ((0 : ℝ) + 1)⁻¹ • smoothCKSpatialDirac (planeWaveIntegral n
        (fun z => z ^ (((0 : ℝ) : ℂ) + 1)) (sphereMulWeight (sphereRestrictCoord n 1))) p :=
  planeWaveIntegral_cpow_zero_ne_printedRecurrence hn hp

/-- **[DSS92, III.4.3, Theorem 4.3.8 (i)], p. 347**, as printed: for `m` even and `ℓ = k + m + 2s`,
`S^±_{−ℓ−1}(Pₖ)(x) = A_{m−1} S_{k−1}(−ℓ−1) p_{−ℓ−1,k,m}(x) Pₖ(ξ)` on both half spaces fails on
`x₀ < 0` for `k = 0`, `P₀ = 1` (`S_{k−1}` here `planeWaveConstIm n k`). -/
theorem iii_4_3_theorem_4_3_8_i_printed {n : ℕ} (hn : 2 ≤ n) (he : Even n) (s : ℕ) {l : ℕ}
    (hl : l = n + 2 * s) :
    ¬ EqOn (planeWaveIntegral n (fun z => z ^ (-((l + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord n 1)))
        (fun p => ((sphereMeasure (n - 1)).real univ * planeWaveConstIm n 0 (-(l + 1 : ℕ))) •
          planeWaveInnerNeg n s 1 p) {p | p.1 < 0} :=
  planeWaveIntegral_zpow_neg_succ_sphereMulWeight_ne_printed hn he s hl

/-- **[DSS92, III.5.2], p. 349**, as printed: with `Ω₊ = ½(1 − ω)`, `ω ∈ S^{m−1}`, the relation
`−iω Ω₊ = Ω₊` fails, in `ℂ ⊗ Cl_{0,m}`. -/
theorem iii_5_2_printed {m : ℕ} {ω : EuclideanPoint m} (hω : euclideanNormSq ω = 1) :
    negIVec ω * ((1 / 2 : ℂ) •
        (1 - (1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm m) ω)) ≠
      (1 / 2 : ℂ) • (1 - (1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm m) ω) :=
  negIVec_mul_printedIdempotent_ne hω

/-- **[DSS92, III.5.3], p. 356**, as printed: the last display
`R^{(α)}_m(x) = 2^α π^{−m/2} |x|^{α−m}
[F(α)Γ((m+α)/2)/Γ(−α/2) − G(α)Γ((m+α+1)/2)/Γ((1−α)/2) · x/|x|]` does not follow from the
display before it, `R^{(α)}_m(x) = 2^α π^{−m/2} [F(α)Γ((m+α)/2)/Γ(−α/2) |x|^{−α−m} +
G(α)Γ((m+α−1)/2)/(2Γ((1−α)/2)) ∂ₓ|x|^{1−α−m}]`: the two differ at `α = −1`, `m ≠ 2`, for
`x ≠ 0` with `|x| ≠ 1`, in `ℂ ⊗ Cl_{0,m}`. -/
theorem iii_5_3_printed (a b : ℤ) {m : ℕ} (hm : m ≠ 2) {x : EuclideanPoint m} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x ≠ 1) :
    ((2 : ℂ) ^ (-1 : ℂ) * (Real.pi : ℂ) ^ (-(m : ℂ) / 2) *
          rieszRadius x ^ ((-1 : ℂ) - m)) •
        ((rieszF a b (-1) * Complex.Gamma ((m + -1) / 2) / Complex.Gamma (-(-1) / 2)) • 1 -
          (rieszG a b (-1) * Complex.Gamma ((m + -1 + 1) / 2) / Complex.Gamma ((1 - -1) / 2) *
            (rieszRadius x)⁻¹) • ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ≠
      ((2 : ℂ) ^ (-1 : ℂ) * (Real.pi : ℂ) ^ (-(m : ℂ) / 2)) •
        ((rieszF a b (-1) * Complex.Gamma ((m + -1) / 2) / Complex.Gamma (-(-1) / 2) *
            rieszRadius x ^ (-(-1 : ℂ) - m)) • 1 +
          (rieszG a b (-1) * Complex.Gamma ((m + -1 - 1) / 2) /
              (2 * Complex.Gamma ((1 - -1) / 2))) •
            ((1 : ℂ) ⊗ₜ[ℝ] smoothDirac (fun y => euclideanNormSq y ^ ((1 - -1 - (m : ℝ)) / 2) •
              (1 : EuclideanCliffordAlgebra m)) x)) :=
  printedRieszKernel_ne_smoothDirac a b hm hx hx1

/-- **[DSS92, IV.1, Theorem 1.6], p. 365**, as printed:
`ℰ^{m−k,k} = {ω ∈ ℰ^k | (∂_x ⌟)^{m−2k−1} ω = 0}` fails for `2k < m`: for a nonzero primitive
`k`-form `p`, the form `(dx)^{m−2k} ∧ p` of `ℰ^{m−k,k}` has `(∂_x ⌟)^{m−2k−1} (dx)^{m−2k} ∧ p ≠ 0`. -/
theorem iv_1_theorem_1_6_printed {m : ℕ} {S : Type*} [AddCommGroup S]
    [Module (EuclideanCliffordAlgebra m) S] {k : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm k p) (hp0 : p ≠ 0) (hk : 2 * k < m) :
    diracContract^[m - 2 * k - 1] (dxWedge^[m - 2 * k] p) ≠ 0 :=
  diracContract_iterate_dxWedge_iterate_ne_zero hp hp0 hk

/-- **[DSS92, IV.2, Lemma 2.6], p. 371**, as printed: for `ω = (dx)^{k−j} ∧ ω′`, `ω′ ∈ ℰ^{j,j}`,
`j < k`, `j ≤ m − k`, `∂_x^{(j−1)} ω = (−1)^{k−j}(j − 1 + k − m)(dx)^{k−j−1} ∧ d^{(j−1)} ω′` fails for
smooth forms on `ℝ^m`, `m = 3`, `j = 1`, `k = 2`. -/
theorem iv_2_lemma_2_6_printed :
    ∃ w' : Finset (Fin 3) → smoothCliffordSubmodule 3, IsPrimitiveForm 1 w' ∧
      formDiracComp (smoothPartialLinear 3) 2 (1 - 1) (dxWedge^[2 - 1] w') ≠
        ((-1 : ℤ) ^ (2 - 1) * ((1 : ℤ) - 1 + 2 - 3)) •
          dxWedge^[2 - 1 - 1] (formDerivComp (smoothPartialLinear 3) 1 (1 - 1) w') :=
  exists_formDiracComp_dxWedge_ne_printed

/-- **[DSS92, IV.5], p. 380**, as printed: "if `f` is a left monogenic function and `g` is a right
monogenic function, then the form `f dσ g` is closed" fails for `m = 2`: for `f = 1` and
`g = x₁ + x₂ e₁e₂`, `d(f dσ g) = (∂_x g) dx₁ ∧ dx₂ ≠ 0` (coordinates indexed from `0`). -/
theorem iv_5_printed :
    ∃ f g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2,
      smoothDirac f = 0 ∧ smoothRightDirac g = 0 ∧
        formDerivTop (fun A x => f x * dsigmaForm g A x) 0 ≠ 0 :=
  exists_formDerivTop_mul_dsigmaForm_ne_zero

/-- **[DSS92, IV.6.2, Definition 6.2.2], p. 384**, as printed: the grand residue
`Rs_Σ μ [ν] = ∫_Σ Res_Σ(μ ∧ ν)` of a left monogenic `k`-form `μ ∈ M^k_l` against
`ν ∈ M̃^{m−k−1}_r` is not well defined: for `m = 3`, `k = 0` and `Σ` the origin, the residue of
`μ ∧ ν` at `0`, its integral over a sphere `|y| = r` about it, depends on `r`. -/
theorem iv_6_2_definition_6_2_2_printed :
    ∃ μ ν : Finset (Fin 3) → smoothCliffordSubmodule 3,
      IsMonogenicForm (smoothPartialLinear 3) false 0 μ ∧ IsRightMonogenicForm true (3 - 0 - 1) ν ∧
        formSphereIntegral (n := 2) 0 1 (formWedgeFun (fun A => (μ A : EuclideanPoint 3 → _))
            (fun A => (ν A : EuclideanPoint 3 → _))) ≠
          formSphereIntegral (n := 2) 0 2 (formWedgeFun (fun A => (μ A : EuclideanPoint 3 → _))
            (fun A => (ν A : EuclideanPoint 3 → _))) :=
  exists_isMonogenicForm_isRightMonogenicForm_formSphereIntegral_ne

/-- **[DSS92, IV.6.2, Theorem 6.2.3], p. 385**, as printed: `μ ∈ M^k_r` and `ν ∈ M^{m−k−1}_l` do not
make `μ ∧ ν` closed, which the theorem's sum of residues needs, for `m` even: for `m = 2`, `k = 0`,
`μ = x₁ + x₂ e₁e₂` and `ν = dx₁ + e₂e₁ dx₂`, both with the forms `M`, `d(μ ∧ ν) ≠ 0`
(coordinates indexed from `0`). -/
theorem iv_6_2_theorem_6_2_3_printed :
    ∃ (μ : smoothCliffordSubmodule 2) (ν : Finset (Fin 2) → smoothCliffordSubmodule 2),
      IsRightMonogenicForm false 0 (zeroForm μ) ∧
        IsMonogenicForm (smoothPartialLinear 2) false 1 ν ∧
        formDeriv (smoothPartialLinear 2) (smoothFormWedge (zeroForm μ) ν) ≠ 0 :=
  exists_isRightMonogenicForm_isMonogenicForm_formDeriv_ne_zero

/-- **[DSS92, II.1.3, Corollary 1.3.3, p. 164, and p. 165]**, as printed:
`P_k S_k = (k + m − 1 − Γ)/(2k + m − 1) S_k` for every `k ∈ ℕ`, `S_k` the restriction of a
harmonic `h` of degree `k`, and `m = 1` admitted in Chapter II (the operator `P(k)` of p. 165 is
the same fraction times `S(k)`), fails at `k = 0`, `m = 1`: the fraction is then `0/0`, read
`0⁻¹ = 0`, and gives `P_0 S_0 = 0`, while `P_0 S_0 = S_0 ≠ 0` for `S_0 = 1` on `S¹`. -/
theorem ii_1_3_corollary_1_3_3_printed :
    ¬ ∀ (m k : ℕ) (h : CliffordPolynomial (m + 1)), 1 ≤ m →
      h ∈ homogeneousHarmonicSubmodule (m + 1) k →
        sphericalMonogenicProjection (m + 1) k (sphereRestrictL2 (m + 1) h) =
          sphereRestrictL2 (m + 1) (((2 * k + m - 1 : ℝ))⁻¹ •
            (((k + m - 1 : ℝ)) • h - polynomialAngular h)) :=
  not_forall_sphericalMonogenicProjection_sphereRestrictL2_eq_printed

/-- **[DSS92, II.2.3.4, p. 239]**, as printed: from `∑_σ ω^σ B_σ = 0` with `ω^σ B_σ ∈ M^σ_(k)`,
"as for any `σ, τ ∈ {0, 1}ⁿ` with `σ ≠ τ`, `M^σ_(k) ∩ M^τ_(k) = {0}`, we find that for all `σ`"
the terms vanish: the inference fails for `n = 2`, four real subspaces with pairwise trivial
intersections carrying nonzero vectors with sum `0` (four lines in a plane). -/
theorem ii_2_3_4_printed :
    ¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (M : (Fin 2 → Fin 2) → Submodule ℝ V)
      (B : (Fin 2 → Fin 2) → V), (∀ σ τ, σ ≠ τ → M σ ⊓ M τ = ⊥) → (∀ σ, B σ ∈ M σ) →
        ∑ σ, B σ = 0 → ∀ σ, B σ = 0 :=
  not_forall_eq_zero_of_pairwise_inf_eq_bot ℝ

/-- **[DSS92, III.1.1.5, (1.26), p. 301]**, as printed:
`γ^α_{0,m,k} = ⟨P_k, P_k⟩_α = (1/2) A_m B(m/2 + k, α + 1)`, `B(a, b) = Γ(a)Γ(b)/Γ(a + b)`, for the
`P_k` normalized on p. 290 by `∫_{S^{m−1}} P̄_k P_k dΣ = 1`, fails for `m = 3`, `A_3 = 4π`: such a
`P_0` has `γ^α_{0,3,0} = (1/2) B(3/2, α + 1)`. -/
theorem iii_1_1_5_equation_1_26_printed {α : ℝ} (hα : -1 < α) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial 3), P ∈ homogeneousMonogenicSubmodule 3 k →
      sphereInner (sphereRestrict 3 P) (sphereRestrict 3 P) = 1 →
        gegenbauerInner α P P = ((1 / 2) * (sphereMeasure 3).real univ *
          (Real.Gamma (((3 : ℕ) : ℝ) / 2 + k) * Real.Gamma (α + 1) /
            Real.Gamma (((3 : ℕ) : ℝ) / 2 + k + (α + 1)))) • 1 :=
  not_forall_gegenbauerInner_self_eq_printed (by norm_num) hα
    (ne_of_gt (by rw [sphereMeasure_real_univ_three]; linarith [Real.two_le_pi]))

/-- **[DSS92, III.1.2.3, proof of Theorem 6, p. 307]**, as printed:
`γ_{0,m,k} = ⟨P_k, P_k⟩ = ∫₀^∞ r^{m−1+2k} e^{−r²/2} A_m dr`, the sphere integral
`∫_{S^{m−1}} P̄_k P_k dσ` taken as the area `A_m`, fails for `m = 3`, `A_3 = 4π`: a `P_0` with
`∫ P̄_0 P_0 dσ = 1` has `⟨P_0, P_0⟩ = ∫₀^∞ r² e^{−r²/2} dr`. -/
theorem iii_1_2_3_theorem_6_printed :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial 3), P ∈ homogeneousMonogenicSubmodule 3 k →
      sphereInner (sphereRestrict 3 P) (sphereRestrict 3 P) = 1 →
        hermiteInner P P = (∫ r in Ioi (0 : ℝ),
          r ^ (3 - 1 + 2 * k) * Real.exp (-r ^ 2 / 2) * (sphereMeasure 3).real univ) • 1 :=
  not_forall_hermiteInner_self_eq_printed (by norm_num)
    (ne_of_gt (by rw [sphereMeasure_real_univ_three]; linarith [Real.two_le_pi]))

/-- **[DSS92, III.2.2, proof of Theorem 2.2.3 (ii), p. 316]**, as printed: putting
`ω = cos θ + sin θ ω̲`, `ω̲ ∈ S^{m−1}`, `θ ∈ [−π, π]`,
`∫_{S^m} f dΣ = ∫_{−π}^{π} sin^{m−1} θ ∫_{S^{m−1}} f(cos θ, sin θ ω̲) dΣ(ω̲) dθ` fails for every
even `m ≥ 2`, at `f = 1`: the right side is `0`, `sin^{m−1}` being odd, the left `A_{m+1} > 0`.  The
point `(x₀, x̲)` of `ℝ^{m+1}` is `Fin.cons x₀ x̲`. -/
theorem iii_2_2_theorem_2_2_3_ii_printed {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ¬ ∀ f : EuclideanPoint (m + 1) → ℝ, Continuous f →
      ∫ ω, f (euclideanSpaceEquiv (m + 1) ω) ∂sphereMeasure (m + 1) =
        ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (m - 1) *
          ∫ ω, f (Fin.cons (Real.cos θ) (Real.sin θ • euclideanSpaceEquiv m ω))
            ∂sphereMeasure m :=
  not_forall_integral_unitSphere_eq_printedPolar hm hm0

/-- **[DSS92, III.5.2, p. 353]**, as printed: "it thus suffices to put `1^α = e^{2ℓπiα}`,
`1^β = e^{2nπiβ}`, `(−1)^α = e^{(2ℓ'+1)πiα}`, `(−1)^β = e^{(2n'+1)πiβ}`" (the first printed
`ℓ^{2ℓπiα}`), with `ℓ, n, ℓ', n'` independent, "to arrive at" `(−iy)^α (−iy)^β = (−iy)^{α+β}`: this
fails at every `y ≠ 0` on every branch of `(−iy)^{α+β}`, for `α = β = 1/2`, `ℓ = 0`, `n = 1`,
`ℓ' = n' = 0`, where `1^α 1^β = −1`. -/
theorem iii_5_2_branches_printed {m : ℕ} {y : EuclideanPoint m} (hy : y ≠ 0) :
    ¬ ∀ (l n l' n' : ℤ) (α β : ℂ), ∃ a b : ℤ,
      rieszSymbol l l' α y * rieszSymbol n n' β y = rieszSymbol a b (α + β) y :=
  fun H => let ⟨a, b, h⟩ := H 0 1 0 0 (1 / 2) (1 / 2)
    rieszSymbol_mul_ne_of_independent_branches hy 0 0 a b h

end CliffordAnalysis.DSS92
