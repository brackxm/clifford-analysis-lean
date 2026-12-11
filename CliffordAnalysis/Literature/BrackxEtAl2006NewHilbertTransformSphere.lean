/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereDTransformScheme
public import CliffordAnalysis.Hardy.HalfSpaceConjugateHarmonic
public import CliffordAnalysis.Spherical.ProjectionKernelPlane
public import CliffordAnalysis.Spherical.SurfaceFischer
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# [BDeSE06]: A new Hilbert transform on the unit sphere in `ℝᵐ`

F. Brackx, H. De Schepper and D. Eelbode, "A new Hilbert transform on the unit sphere in `ℝᵐ`,"
*Complex Variables and Elliptic Equations* 51(5–6), 2006, 453–462, doi:10.1080/17476930500481574,
dedicated to R. Delanghe on his 65th birthday. Read in the authors' preprint (9 pp., numbered 1–9),
whose pages are cited. §1, pp. 1–2: introduction. §2, pp. 2–4: Clifford analysis. §3, pp. 4–6:
Definition 1, Theorem 1 (recalled from [BDeS04]), the scheme (A)–(C). §4, pp. 6–8: the interior
`D`-transform, Definition 2, Theorem 2. §5, pp. 8–9: the exterior `D`-transform, Definition 3,
Theorem 3, remarks (i)–(iii).

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library. The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`), the Dirac
operator `∂` (`smoothDirac`), `E` (`smoothEuler`), `Γ` (`smoothAngular`, on polynomials
`polynomialAngular`), `L₂(S^{m−1})` with values in `ℝ_{0,m}` (`CliffordSphereL2 m`, the real inner
product, the scalar part of the Clifford-valued one), the projections `P_k`, `Q_k` onto `M⁺(k)`,
`M⁻(k) = ω M⁺(k)` (`(sphericalDiracPiece m (.inl k)).starProjection`,
`(sphericalDiracPiece m (.inr k)).starProjection`), `S_k` onto the spherical harmonics
(`cliffordSphericalHarmonicProjection`; for real `f`, `sphericalHarmonicProjection`), and the
homogeneous harmonic polynomial `S_k[f](x)` with restriction `S_k[f]`
(`sphericalHarmonicComponentPoly`); the Poisson transform `P[f]` (`spherePoissonTransform`, with
`1/A_m`), the Kelvin inversion `K` (`kelvinTransform`), `P^ext[f] = K(P^int[f])`, the potential `h`
of Theorem 1 with `c = 0`, `C = 0` (`spherePoissonPotential`, coordinatewise), the `D`-transforms
`D^int` (`sphereInteriorHilbert`, [BDeS09]'s `H⁺`) and `D^ext` (`sphereExteriorDTransform`).

Where the formal statement departs from the paper:

* §1 (the half plane) is stated in the CK model of [BDKDE05] at `m = 1`, `i = e₁`, for a test
  function `f`, the limits pointwise, as `section_3_conjugate` there; the abstract's recollection of
  Bell's Hilbert transform on a smooth planar domain is not stated;
* §2: `x y = −⟨x, y⟩ + x ∧ y` is stated through its two parts; `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²`
  as `r²Δ = (E + Γ)(m − 2 + E − Γ)`; `Γ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)` as `−½ ∑_{i,j}`; (2) for `S_k`
  of degree `k + 1`, with `Q_k` as `ω M_k` and as the restrictions of the outer spherical
  monogenics; the decomposition through `Γ` and the eigenvalues term by term on polynomials;
* Definition 1 and Theorem 1 with [BDeS04]'s reading of a radially normal domain (open, not
  containing `0`, containing with each `x = rω` the radial segment from `cω`), so the ball is the
  punctured ball, and `W`-valued read as bivector-valued (`theorem_1`);
* (A)–(C): non-tangential `L₂` boundary values are radial `L₂` limits of the traces `ω ↦ u(rω)`;
  "harmonic" is `HarmonicOnNhd` of the coordinates; "vanishing at infinity" is the limit `0` along
  the cocompact filter, stated for `m ≥ 3` (for `m = 2` it fails, see *Errata*); "unique" is: any
  harmonic function with these boundary values (and, outside, vanishing at infinity) is `P^int[f]`,
  respectively `P^ext[f]`;
* §4: the construction is stated for Clifford-valued `f` from the start (the paper's componentwise
  extension); the series are pointwise `HasSum`s in the ball, `S_k[f](x) = rᵏ S_k[f](ω)` being the
  homogeneity of `sphericalHarmonicComponentPoly`; `h` and `−Γ[h]` in the punctured ball (the
  paper's `h(rω)` is undefined at `0`), `m ≥ 3` (for `m = 2` the term `k = 0` of `h` diverges); the
  boundary value of `Q^int[f]` is that of the Poisson transform of `D^int[f]`, which `Q^int[f]` is
  (`section_4_complement`); the Legendre polynomials `P_{k,m}` are `C_k^{(m−2)/2}/C_k^{(m−2)/2}(1)`
  for `m ≥ 3` and `T_k` for `m = 2`; in the Gegenbauer forms of `P_k`, `Q_k` the term with `C_{−1}`
  is absent for `k = 0` and the `L₂` identities hold almost everywhere;
* in Definitions 2–3 the expansions are sums over `ℕ ⊕ ℕ`, `P_k` at `inl k`, `Q_j` at `inr j`, and
  the multiplier `(m + k − 2)/k` of `Q_{k−1}` is `(m + j − 1)/(j + 1)`; for `m = 2` the term
  `k = 0`, `0/0`, is `0`; "bounded linear" is linearity with `‖D f‖ ≤ C‖f‖`; in the proof of Theorem
  2 the double sums are sums over `ℕ × ℕ`;
* §5: `P^ext[f] = ∑ K(S_k[f])` with `K(S_k)(rω) = r^{2−k−m} S_k(ω)` stated as two theorems; the
  harmonic complement of `P^ext[f]` ("obtained in a similar way") is not stated: the paper prints
  no formula for it, and the reading by analogy with §4, through Definition 3's `D^ext` (which has
  no `−P₀` term), fails on constants (`P^ext[1] = r^{2−m}` is not monogenic for `m ≥ 3`, while
  `D^ext[1] = 0`); the exterior construction is stated through `H⁻` in [BDeS09, Proposition 7.4
  (ii)] (`BDeS09.proposition_7_4_ii`), and since the paper's own reading is ambiguous, it is
  recorded here as a departure, not as an erratum; remark (ii)'s
  "reduce to the circular Hilbert transform" is stated on the harmonics of degree `k ≥ 1`:
  `D^int[p|_S] = −e₁e₂ q|_S` for the harmonic conjugate `q` of `p` (`i = −e₁e₂`), constants going to
  `0`; remark (iii) and the commentary (the scheme diagrams, the terminology "harmonic complement")
  are not stated;
* §3's remark that the angular conjugate harmonic `v = −e_r w` is not harmonic is stated for one
  `u`: `u = x₁` in `ℝ³`, with the potential of §4 (`c = 0`, `C = 0`, `h = x₁/2`).

The section *Errata* states, for the paper's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDeSE06]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSE06

/-! ### §1: the half plane ([BDeSE06, §1], pp. 1–2) -/

/-- **[BDeSE06, §1], p. 1**, in the CK model at `m = 1` (`i = e₁`): for a test function `f`,
`F = P[f]` and `G = Q[f]` are conjugate harmonic in the upper half plane, `F + iG` is (twice) the
holomorphic Cauchy integral, and as `y → 0+`, `F → f` and `G → H[f]`. -/
theorem section_1 {f : EuclideanPoint 1 → EuclideanCliffordAlgebra 1}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f))
    {U V C : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1}
    (hU : U = fun p => (euclideanCliffordCoordinateEquiv 1).symm
      (∫ y, euclideanCliffordCoordinateEquiv 1 ((cauchyKernelE 1 (p.1, p.2 - y) -
        cauchyKernelE 1 (-p.1, p.2 - y)) * f y)))
    (hV : V = fun p => (euclideanCliffordCoordinateEquiv 1).symm
      (∫ y, euclideanCliffordCoordinateEquiv 1 ((cauchyKernelE 1 (p.1, p.2 - y) +
        cauchyKernelE 1 (-p.1, p.2 - y)) * f y)))
    (hC : C = fun p => (euclideanCliffordCoordinateEquiv 1).symm
      (∫ y, euclideanCliffordCoordinateEquiv 1 (cauchyKernelE 1 (p.1, p.2 - y) * f y))) :
    (∀ p : ℝ × EuclideanPoint 1, 0 < p.1 →
      smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0) ∧
      (∀ p, 0 < p.1 → U p + V p = (2 : ℝ) • C p) ∧
      SmoothCKMonogenicOnNhd C {p | 0 < p.1} ∧
      ∀ x : EuclideanPoint 1,
        Tendsto (fun x₀ : ℝ => euclideanCliffordCoordinateEquiv 1 (U (x₀, x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv 1 (f x))) ∧
        Tendsto (fun x₀ : ℝ => euclideanCliffordCoordinateEquiv 1 (V (x₀, x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv 1 (hilbertTransform 1 f x))) :=
  halfSpace_conjugateSystem le_rfl hf hfc hU hV hC

/-! ### §2: Clifford analysis ([BDeSE06, §2], pp. 2–4) -/

/-- **[BDeSE06, §2], p. 2**: `eᵢeⱼ + eⱼeᵢ = −2δᵢⱼ`; for vectors `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y +
      CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDeSE06, §2], p. 3**: `x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_2_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSE06, §2], p. 3**: `x² = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSE06, §2], p. 3**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDeSE06, §2], p. 3**: `E(x) = (1/a_m) x̄/|x|ᵐ` is the fundamental solution of `∂`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-- **[BDeSE06, §2], p. 3**: `(∂f)‾ = −f̄∂`, so `f` is left monogenic iff `f̄` is right monogenic.
-/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDeSE06, §2], p. 3**: `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSE06, §2], p. 3**: a monogenic function in `Ω` is harmonic. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDeSE06, (1)], p. 3**: `∂ = ω∂_r + (1/r)∂_ω = ω(∂_r − (1/r)ω∂_ω)`, here `∂ = ω(∂_r + Γ/r)`
with `Γ = −ω∂_ω`, at `x ≠ 0`. -/
theorem equation_1 {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDeSE06, §2], p. 3**: the Laplace operator in spherical form,
`r²Δ = (E + Γ)(m − 2 + E − Γ) = E² + (m − 2)E + Δ*`, `Δ* = Γ(m − 2 − Γ)`. -/
theorem section_2_polar_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      smoothEuler (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x +
        smoothAngular (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x :=
  euclideanNormSq_smul_smoothLaplacian hf x

/-- **[BDeSE06, §2], pp. 3–4**: `∂ = (ω/r)(E + Γ)`, `E = r∂_r` and `Γ = −ω∂_ω`, at `x ≠ 0`. -/
theorem section_2_euler_angular {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac f x = (euclideanNorm x)⁻¹ •
      (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
        (smoothEuler f x + smoothAngular f x)) :=
  smoothDirac_eq_div_mul_euler_add_angular f hx

/-- **[BDeSE06, §2], p. 4**: `Γ = −ω ∧ ∂_ω = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`, as `−½ ∑_{i,j}`. -/
theorem section_2_angular {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    smoothAngular f x = -((1 / 2 : ℝ) • ∑ i, ∑ j,
      (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)) *
          smoothAngularPart i j f x) :=
  smoothAngular_eq_sum_smoothAngularPart f x

/-- **[BDeSE06, §2], p. 4**: for `P_k` homogeneous monogenic of degree `k`,
`Q_k(x) = x̄ P_k(x)/|x|^{m+2k}` is monogenic in `ℝᵐ ∖ {0}` and homogeneous of degree
`−(m + k − 1)`. -/
theorem section_2_outer {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    IsOuterSphericalMonogenic k (fun x => (euclideanNorm x ^ (m + 2 * k))⁻¹ •
      (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        cliffordPolynomialRealize m P x)) :=
  isOuterSphericalMonogenic_conj_mul hP

/-- **[BDeSE06, §2], p. 4**, corrected: the restriction of `Q_k(x) = x̄ P_k(x)/|x|^{m+2k}` to the
sphere is `−ω P_k(ω)` (the printed `ω P_k(ω)` is `section_2_outer_printed`). -/
theorem section_2_outer_restrict {m : ℕ} (P : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (k : ℕ) {ω : EuclideanPoint m} (hω : euclideanNorm ω = 1) :
    (euclideanNorm ω ^ (m + 2 * k))⁻¹ •
        (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) ω) * P ω) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm m) ω * P ω) :=
  outerSphericalMonogenic_restrict P k hω

/-- **[BDeSE06, (2)], p. 4**: `S_k(ω) = P_k(ω) + Q_{k−1}(ω)`, the spherical harmonics of degree
`k + 1` being the direct sum of the inner spherical monogenics of degree `k + 1` and the outer ones
of order `k`, `m ≥ 2`. -/
theorem equation_2 {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (homogeneousHarmonicSubmodule m (k + 1)).map (sphereRestrict m) =
        sphericalMonogenicSubmodule m (k + 1) ⊔
          (outerSphericalMonogenicSubmodule m k).map (sphereRestrictFunction m) ∧
      Disjoint (sphericalMonogenicSubmodule m (k + 1))
        ((outerSphericalMonogenicSubmodule m k).map (sphereRestrictFunction m)) :=
  map_homogeneousHarmonicSubmodule_sphereRestrict hm k

/-- **[BDeSE06, (2)], p. 4**, in `L₂`: `S_{k+1}[f] = P_{k+1}[f] + Q_k[f]` (and `S_0 = P_0`). -/
theorem equation_2_L2 {m : ℕ} (k : ℕ) (f : CliffordSphereL2 m) :
    cliffordSphericalHarmonicProjection m (k + 1) f =
      sphericalMonogenicProjection m (k + 1) f + sphericalMonogenicPositionProjection m k f :=
  cliffordSphericalHarmonicProjection_succ_apply k f

/-- **[BDeSE06, §2], p. 4**: `ΓP_k = −kP_k`, `ΓQ_{k−1} = (m + k − 2)Q_{k−1}`,
`S_k = ((k + m − 2) − Γ)/(2k + m − 2) S_k + (k + Γ)/(2k + m − 2) S_k`, the two terms `P_k` and
`Q_{k−1}`, here at degree `k + 1`, `m ≥ 1`; and
`−Γ S_k/(m + k − 2) = (k/(m + k − 2)) P_k − Q_{k−1}`. -/
theorem section_2_decomposition {m : ℕ} (hm : 0 < m) {k : ℕ} {A B : CliffordPolynomial m}
    (hA : A ∈ homogeneousMonogenicSubmodule m (k + 1))
    (hB : B ∈ homogeneousMonogenicSubmodule m k) :
    polynomialAngular A = -((k : ℝ) + 1) • A ∧
      polynomialAngular (polynomialPosition B) = ((k : ℝ) + m - 1) • polynomialPosition B ∧
      harmonicMonogenicProjection m (k + 1) (A + polynomialPosition B) = A ∧
      ((2 * ((k + 1 : ℕ) : ℝ) + m - 2))⁻¹ • (((k : ℝ) + 1) • (A + polynomialPosition B) +
        polynomialAngular (A + polynomialPosition B)) = polynomialPosition B ∧
      (((m : ℝ) + k - 1) ≠ 0 →
        -(((m : ℝ) + k - 1)⁻¹ • polynomialAngular (A + polynomialPosition B)) =
        (((k : ℝ) + 1) / ((m : ℝ) + k - 1)) • A - polynomialPosition B) :=
  polynomialAngular_harmonic_decomposition hm hA hB

/-! ### §3: the stepwise construction ([BDeSE06, §3], pp. 4–6) -/

/-- **[BDeSE06, Definition 1], p. 4**: the (punctured) unit ball and its complement are radially
normal. -/
theorem definition_1 {m : ℕ} :
    (∀ c : ℝ, 0 < c → c < 1 → ∀ x ∈ {x : EuclideanPoint m | x ≠ 0 ∧ euclideanNorm x < 1},
      x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x),
        (t / euclideanNorm x) • x ∈ {x : EuclideanPoint m | x ≠ 0 ∧ euclideanNorm x < 1}) ∧
    ∀ c : ℝ, 1 < c → ∀ x ∈ {x : EuclideanPoint m | 1 < euclideanNorm x},
      x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x),
        (t / euclideanNorm x) • x ∈ {x : EuclideanPoint m | 1 < euclideanNorm x} :=
  radiallyNormal_ball_exterior

/-- **[BDeSE06, Theorem 1], p. 5** ([BDeS04, Theorem 3]): for `u` real harmonic in a radially
normal `Ω` and `C(ω)` with `Δ*C(ω) = −c^{m−1}(∂_r u)_{r=c}`,
`h(rω) = r^{2−m}(∫_c^r ρ^{m−3}u(ρω) dρ + C(ω))` is harmonic, `w = −Γ[h]` is a bivector-valued
harmonic function, and `u + w` is left monogenic. -/
theorem theorem_1 {m : ℕ} {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint m → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω,
      smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (u y)) x = 0)
    {C : EuclideanPoint m → ℝ} (hC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x)
    (h5 : ∀ x ∈ Ω,
      smoothLaplaceBeltrami (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (C y)) x =
      algebraMap ℝ (EuclideanCliffordAlgebra m)
        (-(c ^ (m - 1) * radialDeriv u ((c / euclideanNorm x) • x)))) :
    (∀ x ∈ Ω, smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m)
      (sphericalConjugatePotential u C c y)) x = 0) ∧
    (∀ x ∈ Ω,
      smoothLaplacian (fun y => -smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        (sphericalConjugatePotential u C c z)) y) x = 0 ∧
      -smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        (sphericalConjugatePotential u C c z)) x ∈ euclideanGrade m 2) ∧
    ∀ x ∈ Ω, smoothDirac (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (u y) +
      -smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra m)
        (sphericalConjugatePotential u C c z)) y) x = 0 :=
  sphericalConjugatePotential_conjugateHarmonic hΩ hc hrad hu hΔu hC hC0 h5

/-- **[BDeSE06, Theorem 1 (3)], p. 5**: `f = u + w = (E − Γ + m − 2)[h]`. -/
theorem theorem_1_iii {m : ℕ} {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {c : ℝ}
    (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint m → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω,
      smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (u y)) x = 0)
    {C : EuclideanPoint m → ℝ} (hC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    algebraMap ℝ (EuclideanCliffordAlgebra m) (u x) +
        -smoothAngular (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x =
      smoothEuler (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x -
        smoothAngular (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x +
        ((m : ℝ) - 2) • algebraMap ℝ _ (sphericalConjugatePotential u C c x) :=
  add_neg_smoothAngular_sphericalConjugatePotential hΩ hc hrad hu hΔu hC hC0 hx

/-- **[BDeSE06, §3], p. 5**: the angular conjugate harmonic `v = −e_r w` is not harmonic: for
`u = x₁` in `ℝ³`, `h` the potential of Theorem 1 with `c = 0`, `C = 0`, `w = −Γ[h]`, `v = −ω w` has
coordinates that are not harmonic in `ℝ³ ∖ {0}`. -/
theorem section_3_angular_not_harmonic :
    ¬ InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (fun x : EuclideanPoint 3 =>
      -(CliffordAlgebra.ι (euclideanQuadraticForm 3) ((euclideanNorm x)⁻¹ • x) *
        -smoothAngular (fun y => algebraMap ℝ (EuclideanCliffordAlgebra 3)
          (sphericalConjugatePotential (fun z => z 0) (fun _ => 0) 0 y)) x)))
      ((euclideanSpaceEquiv 3) ⁻¹' {x | x ≠ 0}) :=
  not_harmonicOnNhd_angularConjugate

/-- **[BDeSE06, §3 (A)], p. 5**: the Poisson transform `P[f]` is harmonic in `ℝᵐ ∖ S^{m−1}`,
`m ≥ 2`. -/
theorem section_3_A_harmonic {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (spherePoissonTransform m f))
      ((euclideanSpaceEquiv m) ⁻¹' {x | euclideanNorm x ≠ 1}) :=
  harmonicOnNhd_spherePoissonTransform hm f

/-- **[BDeSE06, §3 (A)], p. 5**: `P[f]` vanishes at infinity, `m ≥ 3`. -/
theorem section_3_A_vanishing {m : ℕ} (hm : 3 ≤ m) (f : CliffordSphereL2 m) :
    Tendsto (cliffordCoordinates (spherePoissonTransform m f)) (cocompact (EuclideanPoint m))
      (𝓝 0) :=
  tendsto_cocompact_spherePoissonTransform hm f

/-- **[BDeSE06, §3 (A)], p. 5**: the `L₂` boundary value of `P^int[f]` for `r → 1⁻` is `f`, `m ≥ 2`.
-/
theorem section_3_A_interior {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m)
    (F : ℝ → C(unitSphere m, EuclideanCliffordCoordinates m))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere m,
      F r ω = cliffordCoordinatesL2 (spherePoissonTransform m f)
        (r • (ω : EuclideanSpace ℝ (Fin m)))) :
    Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[<] 1) (𝓝 f) :=
  tendsto_trace_spherePoissonTransform hm f F hF

/-- **[BDeSE06, §3 (A)], p. 5**: `P^int[f]` is the unique harmonic function in the ball with `L₂`
boundary value `f`, `m ≥ 2`. -/
theorem section_3_A_interior_unique {m : ℕ} (hm : 2 ≤ m)
    {u : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hu : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 u)
      (ball (0 : EuclideanSpace ℝ (Fin m)) 1))
    (f : CliffordSphereL2 m) (F : ℝ → C(unitSphere m, EuclideanCliffordCoordinates m))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere m,
      F r ω = cliffordCoordinatesL2 u (r • (ω : EuclideanSpace ℝ (Fin m))))
    (hlim : Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[<] 1) (𝓝 f))
    {x : EuclideanPoint m} (hx : euclideanNorm x < 1) :
    u x = spherePoissonTransform m f x :=
  eq_spherePoissonTransform_of_tendsto hm hu f F hF hlim hx

/-- **[BDeSE06, §3 (A)], p. 5**: the Kelvin inversion is an involution, `K = K⁻¹`. -/
theorem section_3_A_kelvin {m : ℕ} {u : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    kelvinTransform (kelvinTransform u) x = u x :=
  kelvinTransform_kelvinTransform hx

/-- **[BDeSE06, §3 (A)], p. 5**: `P^ext[f] = K(P^int[f])` is harmonic outside the closed ball, with
`L₂` boundary value `f` for `r → 1⁺`, `m ≥ 2`. -/
theorem section_3_A_exterior {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    InnerProductSpace.HarmonicOnNhd
        (cliffordCoordinatesL2 (kelvinTransform (spherePoissonTransform m f)))
        ((euclideanSpaceEquiv m) ⁻¹' {x | 1 < euclideanNorm x}) ∧
      ∀ F : ℝ → C(unitSphere m, EuclideanCliffordCoordinates m),
        (∀ r, 1 < r → ∀ ω : unitSphere m, F r ω = cliffordCoordinatesL2
          (kelvinTransform (spherePoissonTransform m f)) (r • (ω : EuclideanSpace ℝ (Fin m)))) →
        Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[>] 1) (𝓝 f) :=
  spherePoissonExterior_properties hm f

/-- **[BDeSE06, §3 (A)], p. 5**: `P^ext[f]` vanishes at infinity, `m ≥ 3`. -/
theorem section_3_A_exterior_vanishing {m : ℕ} (hm : 3 ≤ m) (f : CliffordSphereL2 m) :
    Tendsto (cliffordCoordinates (kelvinTransform (spherePoissonTransform m f)))
      (cocompact (EuclideanPoint m)) (𝓝 0) :=
  tendsto_cocompact_kelvinTransform_spherePoissonTransform hm f

/-- **[BDeSE06, §3 (A)], p. 5**: `P^ext[f]` is the unique harmonic function outside the closed ball,
vanishing at infinity, with `L₂` boundary value `f` for `r → 1⁺`, `m ≥ 3`. -/
theorem section_3_A_exterior_unique {m : ℕ} (hm : 3 ≤ m)
    {u : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hu : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 u)
      ((euclideanSpaceEquiv m) ⁻¹' {x | 1 < euclideanNorm x}))
    (hinf : Tendsto (cliffordCoordinates u) (cocompact (EuclideanPoint m)) (𝓝 0))
    (f : CliffordSphereL2 m) (F : ℝ → C(unitSphere m, EuclideanCliffordCoordinates m))
    (hF : ∀ r, 1 < r → ∀ ω : unitSphere m,
      F r ω = cliffordCoordinatesL2 u (r • (ω : EuclideanSpace ℝ (Fin m))))
    (hlim : Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[>] 1) (𝓝 f))
    {x : EuclideanPoint m} (hx : 1 < euclideanNorm x) :
    u x = kelvinTransform (spherePoissonTransform m f) x :=
  eq_kelvinTransform_spherePoissonTransform_of_tendsto hm hu hinf f F hF hlim hx

/-! ### §4: the interior `D`-transform ([BDeSE06, §4], pp. 6–8) -/

/-- **[BDeSE06, §4], p. 6**: `f = ∑ₖ S_k[f]` in `L₂(S^{m−1})`. -/
theorem section_4_expansion {m : ℕ} (f : Lp ℝ 2 (sphereMeasure m)) :
    HasSum (fun k => sphericalHarmonicProjection m k f) f :=
  hasSum_sphericalHarmonicProjection f

/-- **[BDeSE06, §4], p. 6**: `S_k[f](ω) = (N(m, k)/A_m) ∫ P_{k,m}(⟨ω, η⟩) f(η) dη`, `m ≥ 3`, the
Legendre polynomial `P_{k,m} = C_k^{(m−2)/2}/C_k^{(m−2)/2}(1)`. -/
theorem section_4_legendre {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (f : Lp ℝ 2 (sphereMeasure m))
    (ξ : unitSphere m) :
    sphericalHarmonicEval m k ξ
        ⟨sphericalHarmonicProjection m k f, sphericalHarmonicProjection_mem k f⟩ =
      Module.finrank ℝ (scalarHarmonicSubmodule m k) / (sphereMeasure m).real Set.univ *
        ∫ ω, (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin m)) ξ) /
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1 * f ω ∂sphereMeasure m :=
  sphericalHarmonicProjection_eval_eq_integral hm k f ξ

/-- **[BDeSE06, §4], p. 6**, `m = 2`: the Legendre polynomials of `ℝ²` are `P_{k,2} = T_k`. -/
theorem section_4_legendre_two (k : ℕ) (f : Lp ℝ 2 (sphereMeasure 2)) (ξ : unitSphere 2) :
    sphericalHarmonicEval 2 k ξ
        ⟨sphericalHarmonicProjection 2 k f, sphericalHarmonicProjection_mem k f⟩ =
      Module.finrank ℝ (scalarHarmonicSubmodule 2 k) / (sphereMeasure 2).real Set.univ *
        ∫ ω, (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) ξ) * f ω ∂sphereMeasure 2 :=
  sphericalHarmonicProjection_two_eval_eq_integral k f ξ

/-- **[BDeSE06, §4], p. 6**: `S_k[f](x)` is the homogeneous harmonic polynomial of degree `k` with
restriction `S_k[f]`, so `S_k(x) = rᵏ S_k(ω)`. -/
theorem section_4_solid {m : ℕ} (k : ℕ) (f : CliffordSphereL2 m) :
    sphericalHarmonicComponentPoly m k f ∈ homogeneousHarmonicSubmodule m k ∧
      sphereRestrictL2 m (sphericalHarmonicComponentPoly m k f) =
        cliffordSphericalHarmonicProjection m k f :=
  ⟨sphericalHarmonicComponentPoly_mem k f, sphereRestrictL2_sphericalHarmonicComponentPoly k f⟩

/-- **[BDeSE06, §4], p. 6**: `P^int[f](x) = ∑ₖ S_k[f](x)` in the ball, `m ≥ 2`. -/
theorem section_4_poisson {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m)
    {x : EuclideanPoint m} (hx : euclideanNorm x < 1) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv m
        (cliffordPolynomialRealize m (sphericalHarmonicComponentPoly m k f) x))
      (euclideanCliffordCoordinateEquiv m (spherePoissonTransform m f x)) :=
  hasSum_spherePoissonTransform hm f hx

/-- **[BDeSE06, §4], p. 6**: each term `r^{2−m} ∫₀ʳ ρ^{m+k−3} S_k(ω) dρ = S_k(x)/(m + k − 2)`. -/
theorem section_4_potential_term {m : ℕ} {u : EuclideanPoint m → ℝ} {k : ℕ} (hk : 3 ≤ m + k)
    (hhom : ∀ x, ∀ t : ℝ, 0 < t → u (t • x) = t ^ k * u x) {x : EuclideanPoint m} (hx : x ≠ 0) :
    sphericalConjugatePotential u (fun _ => 0) 0 x = u x / ((m : ℝ) + k - 2) :=
  sphericalConjugatePotential_homogeneous hk hhom hx

/-- **[BDeSE06, §4], p. 6**: applying Theorem 1 (`c = 0`, `C = 0`) to `P^int[f]`,
`h(x) = ∑ₖ S_k[f](x)/(m + k − 2)` in the punctured ball, `m ≥ 3`. -/
theorem section_4_potential {m : ℕ} (hm : 3 ≤ m) (f : CliffordSphereL2 m)
    {x : EuclideanPoint m} (hx0 : x ≠ 0) (hx : euclideanNorm x < 1) :
    HasSum (fun k : ℕ => ((m : ℝ) + k - 2)⁻¹ • euclideanCliffordCoordinateEquiv m
        (cliffordPolynomialRealize m (sphericalHarmonicComponentPoly m k f) x))
      (euclideanCliffordCoordinateEquiv m (spherePoissonPotential m f x)) :=
  hasSum_spherePoissonPotential hm f hx0 hx

/-- **[BDeSE06, §4], p. 6**: the harmonic complement `Q^int_θ[f](x) = −Γ[h](x) =
−∑ₖ Γ(S_k[f])(x)/(m + k − 2)` (the term `k = 0` is `0`), and it is the Poisson transform of
`D^int[f]`, `m ≥ 3`. -/
theorem section_4_complement {m : ℕ} (hm : 3 ≤ m) (f : CliffordSphereL2 m)
    {x : EuclideanPoint m} (hx0 : x ≠ 0) (hx : euclideanNorm x < 1) :
    HasSum (fun k : ℕ => -(((m : ℝ) + k - 2)⁻¹ • euclideanCliffordCoordinateEquiv m
        (cliffordPolynomialRealize m (polynomialAngular (sphericalHarmonicComponentPoly m k f)) x)))
      (euclideanCliffordCoordinateEquiv m (-smoothAngular (spherePoissonPotential m f) x)) ∧
    -smoothAngular (spherePoissonPotential m f) x =
      spherePoissonTransform m (sphereInteriorHilbert m f) x :=
  hasSum_neg_smoothAngular_spherePoissonPotential hm f hx0 hx

/-- **[BDeSE06, §4], p. 7**: `D^int[f]` acts on each spherical harmonic `S_k` as
`−Γ S_k/(m + k − 2)`, `m ≥ 2`. -/
theorem section_4_boundary_term {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {S : CliffordPolynomial m}
    (hS : S ∈ homogeneousHarmonicSubmodule m k) :
    sphereInteriorHilbert m (sphereRestrictL2 m S) =
      sphereRestrictL2 m (-(((m : ℝ) + k - 2)⁻¹ • polynomialAngular S)) :=
  sphereInteriorHilbert_sphereRestrictL2_of_mem hm hS

/-- **[BDeSE06, §4], p. 7**: the `L₂` boundary value of the harmonic complement
`Q^int_θ[f] = P[D^int[f]]` for `r → 1⁻` is `D^int[f]`, `m ≥ 2`. -/
theorem section_4_boundary {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m)
    (F : ℝ → C(unitSphere m, EuclideanCliffordCoordinates m))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere m,
      F r ω = cliffordCoordinatesL2 (spherePoissonTransform m (sphereInteriorHilbert m f))
        (r • (ω : EuclideanSpace ℝ (Fin m)))) :
    Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[<] 1) (𝓝 (sphereInteriorHilbert m f)) :=
  tendsto_trace_spherePoissonTransform hm _ F hF

/-- **[BDeSE06, §4], p. 7**: `P_{k+1}[f](ω) = −(1/A_m) ω ∫ (C_{k+1}^{m/2}(t) ω − C_k^{m/2}(t) η)
f(η) dη`, `t = ⟨ω, η⟩`, `m ≥ 2`. -/
theorem section_4_P_succ {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (f : CliffordSphereL2 m) :
    sphericalMonogenicProjection m (k + 1) f =ᵐ[sphereMeasure m] fun ω => cliffordEuclideanCoord m
      (-(((sphereMeasure m).real Set.univ)⁻¹ •
          CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m ω)) *
        sphereIntegral fun η =>
          ((gegenbauerPolynomial (((m : ℝ) - 2) / 2 + 1) (k + 1)).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin m)) η) •
              CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m ω) -
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2 + 1) k).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin m)) η) •
              CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m η)) *
          sphereL2Clifford f η) :=
  sphericalMonogenicProjection_succ_ae_eq_neg_mul hm k f

/-- **[BDeSE06, §4], p. 7**: `P_0[f](ω) = −(1/A_m) ω ∫ C_0^{m/2}(t) ω f(η) dη`, `m ≥ 1`. -/
theorem section_4_P_zero {m : ℕ} (hm : 1 ≤ m) (f : CliffordSphereL2 m) :
    sphericalMonogenicProjection m 0 f =ᵐ[sphereMeasure m] fun ω => cliffordEuclideanCoord m
      (-(((sphereMeasure m).real Set.univ)⁻¹ •
          CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m ω)) *
        sphereIntegral fun η =>
          ((gegenbauerPolynomial (((m : ℝ) - 2) / 2 + 1) 0).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin m)) η) •
              CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m ω)) *
          sphereL2Clifford f η) :=
  sphericalMonogenicProjection_zero_ae_eq_neg_mul hm f

/-- **[BDeSE06, §4], p. 7**: `Q_{k+1}[f](ω) = −(1/A_m) ∫ (C_{k+1}^{m/2}(t) ω − C_k^{m/2}(t) η) η
f(η) dη`, `m ≥ 2`. -/
theorem section_4_Q_succ {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (f : CliffordSphereL2 m) :
    sphericalMonogenicPositionProjection m (k + 1) f =ᵐ[sphereMeasure m] fun ω =>
      cliffordEuclideanCoord m (-((sphereMeasure m).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial (((m : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin m)) η) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m ω) -
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin m)) η) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m η)) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m η)) *
          sphereL2Clifford f η) :=
  sphericalMonogenicPositionProjection_succ_ae_eq_printed hm k f

/-- **[BDeSE06, §4], p. 7**: `Q_0[f](ω) = −(1/A_m) ∫ C_0^{m/2}(t) ω η f(η) dη`, `m ≥ 1`. -/
theorem section_4_Q_zero {m : ℕ} (hm : 1 ≤ m) (f : CliffordSphereL2 m) :
    sphericalMonogenicPositionProjection m 0 f =ᵐ[sphereMeasure m] fun ω =>
      cliffordEuclideanCoord m (-((sphereMeasure m).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial (((m : ℝ) - 2) / 2 + 1) 0).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin m)) η) •
            CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m ω)) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m η)) *
          sphereL2Clifford f η) :=
  sphericalMonogenicPositionProjection_zero_ae_eq_printed hm f

/-- **[BDeSE06, Definition 2], p. 7**: `D^int[f] = ∑ₖ (k/(m + k − 2)) P_k[f] − Q_k[f]`, `m ≥ 2`. -/
theorem definition_2 {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => ((k : ℝ) / ((m : ℝ) + k - 2)) •
        (sphericalDiracPiece m (.inl k)).starProjection f)
      (fun k : ℕ => -(sphericalDiracPiece m (.inr k)).starProjection f) i)
      (sphereInteriorHilbert m f) :=
  hasSum_sphereInteriorHilbert hm f

/-- **[BDeSE06, Theorem 2], p. 8**: `D^int` is a self-adjoint bounded linear operator on
`L₂(S^{m−1})`, `‖D^int f‖ ≤ ‖f‖`, `m ≥ 2`. -/
theorem theorem_2 {m : ℕ} (hm : 2 ≤ m) :
    (∀ f g : CliffordSphereL2 m, sphereInteriorHilbert m (f + g) =
      sphereInteriorHilbert m f + sphereInteriorHilbert m g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 m), sphereInteriorHilbert m (c • f) =
      c • sphereInteriorHilbert m f) ∧
    (∀ f : CliffordSphereL2 m, ‖sphereInteriorHilbert m f‖ ≤ ‖f‖) ∧
    (∀ f g : CliffordSphereL2 m,
      inner ℝ (sphereInteriorHilbert m f) g = inner ℝ f (sphereInteriorHilbert m g)) :=
  sphereInteriorHilbert_bounded_selfAdjoint hm

/-- **[BDeSE06, proof of Theorem 2], p. 8**: `‖f‖² = ∑ₖ ‖P_k[f]‖² + ‖Q_k[f]‖²`. -/
theorem theorem_2_parseval {m : ℕ} (f : CliffordSphereL2 m) :
    HasSum (fun k => ‖sphericalMonogenicProjection m k f‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection m k f‖ ^ 2) (‖f‖ ^ 2) :=
  hasSum_norm_sq_sphericalMonogenicProjection_add f

/-- **[BDeSE06, proof of Theorem 2], p. 8**: `‖D^int[f]‖² = ∑ₖ ⟨(k/(m+k−2))P_k[f] − Q_k[f],
(k/(m+k−2))P_k[f] − Q_k[f]⟩`, `m ≥ 2`. -/
theorem theorem_2_norm_inner {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun k : ℕ => inner ℝ
        (((k : ℝ) / ((m : ℝ) + k - 2)) • (sphericalDiracPiece m (.inl k)).starProjection f -
          (sphericalDiracPiece m (.inr k)).starProjection f)
        (((k : ℝ) / ((m : ℝ) + k - 2)) • (sphericalDiracPiece m (.inl k)).starProjection f -
          (sphericalDiracPiece m (.inr k)).starProjection f))
      (‖sphereInteriorHilbert m f‖ ^ 2) :=
  hasSum_inner_self_sphereInteriorHilbert hm f

/-- **[BDeSE06, proof of Theorem 2], p. 8**:
`‖D^int[f]‖² = ∑ₖ (k/(m + k − 2))² ‖P_k[f]‖² + ‖Q_k[f]‖²`, `m ≥ 2`. -/
theorem theorem_2_norm {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun k : ℕ => ((k : ℝ) / ((m : ℝ) + k - 2)) ^ 2 *
        ‖(sphericalDiracPiece m (.inl k)).starProjection f‖ ^ 2 +
        ‖(sphericalDiracPiece m (.inr k)).starProjection f‖ ^ 2)
      (‖sphereInteriorHilbert m f‖ ^ 2) :=
  hasSum_norm_sq_sphereInteriorHilbert hm f

/-- **[BDeSE06, proof of Theorem 2], p. 8**, corrected: `(k/(m + k − 2))² < 1` for all `k`, `m ≥ 3`
(for `m = 2` it is `1`, `k ≥ 1`: `theorem_2_coefficient_printed`). -/
theorem theorem_2_coefficient {m : ℕ} (hm : 3 ≤ m) (k : ℕ) :
    ((k : ℝ) / ((m : ℝ) + k - 2)) ^ 2 < 1 :=
  sphereInteriorHilbertCoeff_inl_sq_lt_one hm k

/-- **[BDeSE06, proof of Theorem 2], p. 8**: `⟨D^int[f], g⟩ = ∑ₖ (k/(m + k − 2))⟨P_k[f], P_k[g]⟩ −
⟨Q_k[f], Q_k[g]⟩`, `m ≥ 2`. -/
theorem theorem_2_inner {m : ℕ} (hm : 2 ≤ m) (f g : CliffordSphereL2 m) :
    HasSum (fun k : ℕ => ((k : ℝ) / ((m : ℝ) + k - 2)) *
        inner ℝ ((sphericalDiracPiece m (.inl k)).starProjection f)
          ((sphericalDiracPiece m (.inl k)).starProjection g) -
        inner ℝ ((sphericalDiracPiece m (.inr k)).starProjection f)
          ((sphericalDiracPiece m (.inr k)).starProjection g))
      (inner ℝ (sphereInteriorHilbert m f) g) :=
  hasSum_inner_sphereInteriorHilbert hm f g

/-- **[BDeSE06, proof of Theorem 2], p. 8**: the double sums
`⟨D^int[f], g⟩ = ∑ₖ ∑ₗ ⟨cₖPₖ[f] − Qₖ[f], Pₗ[g] + Qₗ[g]⟩ = ∑ₖ ∑ₗ ⟨Pₖ[f] + Qₖ[f], cₗPₗ[g] − Qₗ[g]⟩`
and `⟨D^int[f], g⟩ = ⟨f, D^int[g]⟩`, `m ≥ 2`. -/
theorem theorem_2_selfadjoint {m : ℕ} (hm : 2 ≤ m) (f g : CliffordSphereL2 m) :
    HasSum (fun p : ℕ × ℕ => inner ℝ
        (((p.1 : ℝ) / ((m : ℝ) + p.1 - 2)) • (sphericalDiracPiece m (.inl p.1)).starProjection f -
          (sphericalDiracPiece m (.inr p.1)).starProjection f)
        ((sphericalDiracPiece m (.inl p.2)).starProjection g +
          (sphericalDiracPiece m (.inr p.2)).starProjection g))
      (inner ℝ (sphereInteriorHilbert m f) g) ∧
    HasSum (fun p : ℕ × ℕ => inner ℝ
        ((sphericalDiracPiece m (.inl p.1)).starProjection f +
          (sphericalDiracPiece m (.inr p.1)).starProjection f)
        (((p.2 : ℝ) / ((m : ℝ) + p.2 - 2)) • (sphericalDiracPiece m (.inl p.2)).starProjection g -
          (sphericalDiracPiece m (.inr p.2)).starProjection g))
      (inner ℝ (sphereInteriorHilbert m f) g) ∧
    inner ℝ (sphereInteriorHilbert m f) g = inner ℝ f (sphereInteriorHilbert m g) :=
  hasSum_inner_sphereInteriorHilbert_prod hm f g

/-! ### §5: the exterior `D`-transform ([BDeSE06, §5], pp. 8–9) -/

/-- **[BDeSE06, §5], p. 8**: `P^ext[f](x) = ∑ₖ K(S_k[f])(x)` outside the ball, `m ≥ 2`. -/
theorem section_5_exterior {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m)
    {x : EuclideanPoint m} (hx : 1 < euclideanNorm x) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv m (kelvinTransform
        (cliffordPolynomialRealize m (sphericalHarmonicComponentPoly m k f)) x))
      (euclideanCliffordCoordinateEquiv m (kelvinTransform (spherePoissonTransform m f) x)) :=
  hasSum_kelvinTransform_spherePoissonTransform hm f hx

/-- **[BDeSE06, §5], p. 8**: `K(S_k)(rω) = r^{2−k−m} S_k(ω)`. -/
theorem section_5_kelvin_term {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) {r : ℝ} (hr : 0 < r) (ω : unitSphere m) :
    kelvinTransform (cliffordPolynomialRealize m P) (r • euclideanSpaceEquiv m ω) =
      r ^ ((2 : ℝ) - k - m) • cliffordPolynomialRealize m P (euclideanSpaceEquiv m ω) :=
  kelvinTransform_realize_smul_unitSphere hP hr ω

/-- **[BDeSE06, Definition 3], p. 9**: `D^ext[f] = ∑_{k≥1} −P_k[f] + ((m + k − 2)/k) Q_{k−1}[f]`,
`m ≥ 2`. -/
theorem definition_3 {m : ℕ} (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => (if k = 0 then (0 : ℝ) else -1) •
        (sphericalDiracPiece m (.inl k)).starProjection f)
      (fun j : ℕ => (((m : ℝ) + j - 1) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece m (.inr j)).starProjection f) i)
      (sphereExteriorDTransform m f) :=
  hasSum_sphereExteriorDTransform hm f

/-- **[BDeSE06, Theorem 3], p. 9**: `D^ext` is a self-adjoint bounded linear operator on
`L₂(S^{m−1})`, `m ≥ 2`. -/
theorem theorem_3 {m : ℕ} (hm : 2 ≤ m) :
    (∀ f g : CliffordSphereL2 m, sphereExteriorDTransform m (f + g) =
      sphereExteriorDTransform m f + sphereExteriorDTransform m g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 m), sphereExteriorDTransform m (c • f) =
      c • sphereExteriorDTransform m f) ∧
    (∀ f : CliffordSphereL2 m, ‖sphereExteriorDTransform m f‖ ≤ m * ‖f‖) ∧
    (∀ f g : CliffordSphereL2 m,
      inner ℝ (sphereExteriorDTransform m f) g = inner ℝ f (sphereExteriorDTransform m g)) :=
  sphereExteriorDTransform_bounded_selfAdjoint hm

/-- **[BDeSE06, §5, remark (i)], p. 9**: the `D`-transforms of a constant are zero, `m ≥ 2`. -/
theorem remark_i_constants {m : ℕ} (hm : 2 ≤ m) (a : EuclideanCliffordAlgebra m) :
    sphereInteriorHilbert m (sphereRestrictL2 m (CliffordPolynomial.ofClifford a)) = 0 ∧
      sphereExteriorDTransform m (sphereRestrictL2 m (CliffordPolynomial.ofClifford a)) = 0 :=
  sphereDTransforms_const hm a

/-- **[BDeSE06, §5, remark (i)], p. 9**: unlike the Hilbert transform, the `D`-transforms do not
square to the identity (on `1`), `m ≥ 2`. -/
theorem remark_i {m : ℕ} (hm : 2 ≤ m) :
    sphereInteriorHilbert m (sphereInteriorHilbert m
        (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1))) ≠
        sphereRestrictL2 m (CliffordPolynomial.ofClifford 1) ∧
      sphereExteriorDTransform m (sphereExteriorDTransform m
        (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1))) ≠
        sphereRestrictL2 m (CliffordPolynomial.ofClifford 1) ∧
      sphereInteriorHilbert m (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1)) ≠
        sphereHilbert m (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1)) :=
  sphereDTransforms_not_involutive hm

/-- **[BDeSE06, §5, remark (ii)], p. 9**, corrected: for `m = 2` the exterior `D`-transform is minus
the interior one (the printed "coincide" is `remark_ii_printed`). -/
theorem remark_ii (f : CliffordSphereL2 2) :
    sphereExteriorDTransform 2 f = -sphereInteriorHilbert 2 f :=
  sphereExteriorDTransform_two f

/-- **[BDeSE06, §5, remark (ii)], p. 9**: for `m ≥ 3` (indeed every `m ≥ 2`) the interior and
exterior `D`-transforms differ (on the normal `ω`). -/
theorem remark_ii_differ {m : ℕ} (hm : 2 ≤ m) :
    sphereInteriorHilbert m
        (spherePositionL2 m (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1))) ≠
      sphereExteriorDTransform m
        (spherePositionL2 m (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1))) :=
  sphereInteriorHilbert_ne_sphereExteriorDTransform hm

/-- **[BDeSE06, §5, remark (ii)], p. 9**: for `m = 2` the `D`-transforms reduce to the circular
Hilbert transform: on a real harmonic `p` of degree `k ≥ 1` with harmonic conjugate `q`,
`D^int[p] = −e₁e₂ q` and `D^ext[p] = e₁e₂ q`. -/
theorem remark_ii_circular {k : ℕ} (hk : 1 ≤ k) {p q : MvPolynomial (Fin 2) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule 2 k) (hq : q.IsHomogeneous k)
    (h0 : MvPolynomial.pderiv 0 p = MvPolynomial.pderiv 1 q)
    (h1 : MvPolynomial.pderiv 1 p = -MvPolynomial.pderiv 0 q) :
    sphereInteriorHilbert 2 (sphereRestrictL2 2 (CliffordPolynomial.ofMvPolynomial p)) =
        sphereRestrictL2 2 (CliffordPolynomial.tmul
          (-(CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1))) q) ∧
      sphereExteriorDTransform 2 (sphereRestrictL2 2 (CliffordPolynomial.ofMvPolynomial p)) =
        sphereRestrictL2 2 (CliffordPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1)) q) :=
  sphereInteriorHilbert_two_conjugate hk hp hq h0 h1

/-! ### Errata: the printed forms that fail -/

/-- **[BDeSE06, §2], p. 4**, as printed: the restriction `Q_k(ω) = ω P_k(ω)` of
`Q_k(x) = x̄ P_k(x)/|x|^{m+2k}` fails (`k = 0`, `P₀ = 1`, `ω = e₁`); it is `−ω P_k(ω)`
(`section_2_outer_restrict`). -/
theorem section_2_outer_printed :
    ¬ ∀ n k : ℕ, ∀ P ∈ homogeneousMonogenicSubmodule n k, ∀ ω : EuclideanPoint n,
      euclideanNorm ω = 1 →
      (euclideanNorm ω ^ (n + 2 * k))⁻¹ •
          (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) ω) *
            cliffordPolynomialRealize n P ω) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) ω * cliffordPolynomialRealize n P ω :=
  not_outerSphericalMonogenic_restrict_printed

/-- **[BDeSE06, §3 (A)], p. 5**, as printed for `m = 2`: "`P[f]` vanishes at infinity" fails in the
plane, `P[1] = −1` outside the disc. -/
theorem section_3_A_vanishing_printed :
    ¬ ∀ f : CliffordSphereL2 2, Tendsto (cliffordCoordinates (spherePoissonTransform 2 f))
      (cocompact (EuclideanPoint 2)) (𝓝 0) :=
  not_forall_tendsto_cocompact_spherePoissonTransform_two_printed

/-- **[BDeSE06, §3 (A)], p. 5**, as printed for `m = 2`: "`P^ext[f]` vanishes at infinity" fails in
the plane, `P^ext[1] = 1`. -/
theorem section_3_A_exterior_vanishing_printed :
    ¬ ∀ f : CliffordSphereL2 2, Tendsto
      (cliffordCoordinates (kelvinTransform (spherePoissonTransform 2 f)))
      (cocompact (EuclideanPoint 2)) (𝓝 0) :=
  not_forall_tendsto_cocompact_kelvinTransform_spherePoissonTransform_two_printed

/-- **[BDeSE06, proof of Theorem 2], p. 8**, as printed: "`(k/(m + k − 2))² < 1` for all `k ∈ ℕ`"
fails for `m = 2`, `k = 1`; corrected in `theorem_2_coefficient` (`m ≥ 3`). -/
theorem theorem_2_coefficient_printed :
    ¬ ∀ m : ℕ, 2 ≤ m → ∀ k : ℕ, 1 ≤ k → ((k : ℝ) / ((m : ℝ) + k - 2)) ^ 2 < 1 :=
  not_forall_sq_div_lt_one_printed

/-- **[BDeSE06, proof of Theorem 2], p. 8**, as printed: "`‖D^int[f]‖ ≤ ‖f‖²`" fails in every
dimension `m ≥ 2`; the bound is `‖D^int[f]‖ ≤ ‖f‖` (`theorem_2`). -/
theorem theorem_2_bound_printed {m : ℕ} (hm : 2 ≤ m) :
    ¬ ∀ f : CliffordSphereL2 m, ‖sphereInteriorHilbert m f‖ ≤ ‖f‖ ^ 2 :=
  not_forall_norm_sphereInteriorHilbert_le_sq_printed hm

/-- **[BDeSE06, §5, remark (ii)], p. 9**, as printed: "only in the case `m = 2` the interior and
exterior `D`-transforms coincide" fails for `m = 2` itself: there `D^ext = −D^int` (`remark_ii`). -/
theorem remark_ii_printed :
    ¬ ∀ f : CliffordSphereL2 2, sphereInteriorHilbert 2 f = sphereExteriorDTransform 2 f :=
  not_sphereInteriorHilbert_eq_sphereExteriorDTransform_two_printed

end CliffordAnalysis.BDeSE06
