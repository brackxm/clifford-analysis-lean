/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.DualFischerHolomorphic
public import CliffordAnalysis.AnalyticFunctional.DualFischerMonogenic
public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsRepresentation

/-!
# [Som08]: Fourier–Borel transforms in Clifford analysis and the dual Fischer decomposition

F. C. Sommen, "Fourier–Borel transforms in Clifford analysis and the dual Fischer decomposition,"
in T. E. Simos, G. Psihoyios and Ch. Tsitouras (eds.), *Numerical Analysis and Applied
Mathematics, International Conference 2008*, AIP Conference Proceedings 1048, American Institute
of Physics, 2008, 695–696, doi:10.1063/1.2991023.

The extended abstract has no numbered statements; its claim-making displays are stated here as the
paper states them, each proved by one declaration of the library.  The setting: `ℝ_m`
(`EuclideanCliffordAlgebra m`, `eⱼeₖ + eₖeⱼ = −2δⱼₖ`), `x = ∑ xⱼeⱼ` and `u = ∑ uⱼeⱼ`
(`CliffordAlgebra.ι (euclideanQuadraticForm m) x`), `⟨x, u⟩ = ∑ xⱼuⱼ`, the left Dirac operator
`∂ₓ` and the right one `f ↦ f ∂ᵤ` (`polynomialDirac`, `polynomialRightDirac`), right
multiplication by `u` (`polynomialRightPosition`, `f ↦ f(u)u`).

The functionals: `G` is a left `ℝ_m`-linear functional on the polynomials in `u`
(`CliffordPolynomial m →ₗ[ℝ_m] ℝ_m`), given degree by degree, `P = ⨁_d P_d`: a family `G d` of
which only the restriction to the homogeneous polynomials `P_d` of degree `d`
(`homogeneousCliffordSubmodule m d`) is used.  Its Dirac derivative is `(∂ᵤG)_d[f] = −G_{d−1}[f∂ᵤ]`
(`functionalDirac`).  The degree-`d` Fourier–Borel transform `F_d(G)(x) = G_u[⟨x, u⟩ᵈ/d!]` is the
realization of `fourierBorelPolynomial (G d) d`, `⟨x, u⟩ᵈ/d!` in `u` being
`cliffordInnerPowerKernel m d x`.  The Fischer exponential of degree `d` is `E_d(x, u) = Q_u(x)`, `Q_u`
the monogenic Fischer component of `⟨u, ·⟩ᵈ/d!` (`fischerExpKernel m d u`), and `u ↦ E_d(x, u)` is
the right monogenic polynomial `Q̄_x` (`polynomialCliffordConj (fischerExpKernel m d x)`); the
`k`-th Fischer exponential of degree `n` is `fischerExpComponent m n k x u`
(`= (−1)ᵏ E_{n−k}(x, u)/Γₖ`, `Transform/FischerExponential.lean`).

Where the formal statement departs from the paper:

* the analytic and holomorphic functionals on a compact `K ⊂ ℝ^m` (resp. `ℂ^m`) act here on the
  polynomials, degree by degree: for `K` polynomially convex the polynomials are dense in
  `𝒜(K)`, so the restriction determines the functional; the real and the complex readings
  (`𝒜'(K)`, `𝒪'(K)`) coincide on the polynomials;
* the series in the degree are summed for functionals of exponential type `R`
  (`IsFischerExpType`: `|G_d[p]| ≤ C Rᵈ ‖p‖/√d!` in the real Fischer norm, which a bound
  `C sup_{|u| ≤ R} |p(u)|` implies, `isFischerExpType_of_ballBound`), the analytic functions on
  which they act being the series `f = ∑_d f_d` with `∑_d (d + 1) Rᵈ ‖f_d‖/√d! < ∞`, and the
  action of a functional on `f` the series of its actions on the `f_d`; every function holomorphic
  on a closed polydisc `D̄(0, ρ)`, `ρ > R` (values in the complexified Clifford coordinates, real
  parts taken on `ℝ^m`), is such a series (`dual_fischer_holomorphic`, by Cauchy's estimate of its
  Taylor coefficients), while a function only real-analytic near the ball of radius `R` need not
  extend that far and is not covered; a functional carried by any compact `K` is of exponential
  type `R` once `K ⊆ B̄(0, R)` (`compact_carrier`), so compact `K` other than balls enter through
  the smallest ball about `0` containing them; the sums
  `Eₖ = ∑ₙ E_{n,k}`, `exp(⟨x, u⟩) = ∑ₖ xᵏ Eₖ uᵏ`, `F(G) = ∑_d F_d(G)`, `G_u[E(x, u)] = ∑_d G_u[E_d(x, u)]`
  and `G[f] = ∑ₖ (∂ᵤᵏ Mₖ(G))[f]` converge (`fischer_exponential_series`, `fourier_borel_series`,
  `fourier_borel_monogenic_part_series`, `dual_fischer_series`); the sums `x ↦ Eₖ(x, u)`,
  `u ↦ Eₖ(x, u)` and `x ↦ G_u[E(x, u)]` are (left, right, left) monogenic functions on `ℝ^m` for
  `m ≥ 2` (`fischer_exponential_monogenic_series`, `fourier_borel_monogenic_series`, by
  Weierstrass' theorem); for `m = 1` they are stated degree by degree only;
* the topological isomorphisms `M'_r(K) = 𝒜'(K)/∂ᵤ𝒜'(K)` are stated in the form the paper gives
  them in words: a functional vanishes on the (right) monogenic functions iff it has the form
  `∂ᵤG` (`annihilator`); of the topology, the closedness of `∂ᵤ𝒜'(K)` is proved only up to the
  carrier of the primitive, for the pointwise convergence on the polynomials, hence for every finer
  topology (`annihilator_closed`); the openness of the restriction map `𝒜'(K) → M'_r(K)` is read
  in the scale of the exponential-type norms `C` of `IsFischerExpType R C`, whose union over `R`
  and `C` is the inductive limit: a functional on the right monogenics of type `(R, C)` extends,
  through the right Fischer projection onto the right monogenic component, to a monogenic
  functional of type `(R, c_m C)` (`topological_isomorphism`), `c_m` independent of `R` and the
  degree; the inductive-limit topologies themselves are not modelled;
* the closing sentence of p. 696, "isomorphisms between spaces of monogenic functionals and spaces
  of left monogenic functions", is read in the same scale: `G ↦ G_u[E(x, u)] = ∑_d N_d(G)(x)`
  maps the monogenic functionals of type `(R, C)` to the left monogenic series `∑_d g_d`,
  `g_d ∈ M_d`, with `‖g_d‖ ≤ C Rᵈ/√d!` in the Fischer norm (`fourier_borel_monogenic_estimate`),
  every such series is the transform of the monogenic functional `⟨·‾, g_d⟩` of type
  `(R, c_m C)` (`fourier_borel_surjective`), and a functional of exponential type with vanishing
  transform is `0` in `M'_r` (`fourier_borel_injective`); the transforms satisfy
  `|G_u[E(x, u)]| ≤ C e^{R|x|}`, while the converse passage from a sup bound `C e^{R|x|}` on a
  left monogenic function to the Fischer bound of its homogeneous parts is not stated;
* the sign of `∂ᵤG` is the distributional one, `(∂ᵤG)[f] = −G[f∂ᵤ]`, which the paper does not fix;
* the Bessel-exponential (i) is stated with values in `ℂ_m = ℂ ⊗ ℝ_m`
  (`fourierBesselExponential`, `cliffordC`), for `m ≥ 2` and `|x ∧ u| > 0`, where the closed form
  is defined; it is a different function from the Fischer-exponential (ii) (already in degree one
  their bimonogenic parts differ by the factor `m/(m − 1)`), both being "choices";
* the representations 1.–5. of the functionals on the entire right monogenic functions, quoted
  from [DB80], are stated in [DB80]'s setting (`Literature/DelangheBrackx1980Duality.lean`): the
  CK model `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{m+1}`, the left monogenic functions on `ℝ^{m+1}`
  (`ckPolymonogenicSet 0 univ`) and the right `A`-linear functionals bounded by `sup_K |f|`, which
  is [Som08]'s reading up to the reversion; 1. (`representation_smooth`) and 2.
  (`representation_measure`) are read off [DB80]; a smooth function or a measure with compact
  support is a distribution, an analytic functional and (on the restrictions of holomorphic
  functions) a holomorphic functional with compact support, so 3.–5. follow, the spaces of
  distributions, analytic and holomorphic functionals acting on monogenic functions not being
  modelled; the weighted spaces of M. Morimoto and K. Yoshino, which the paper mentions without
  statement, are not restated.

This file is [Som08]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis.Som08

open ClassicalAnalysis

/-- **[Som08, (i)], p. 695**: the Bessel-exponential
`E(x, u) = exp(⟨x, u⟩) 2^{(m−3)/2} Γ((m−1)/2) |x ∧ u|^{(3−m)/2} (J_{(m−3)/2}(|x ∧ u|)
+ (x ∧ u)/|x ∧ u| J_{(m−1)/2}(|x ∧ u|))`, where `|x ∧ u| > 0`. -/
theorem bessel_exponential {m : ℕ} (hm : 2 ≤ m) {x u : EuclideanSpace ℝ (Fin m)}
    (hw : 0 < wedgeNormSq x u) :
    fourierBesselExponential m x u = Real.exp (inner ℝ x u) •
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x u) ^ ((3 - (m : ℝ)) / 2)) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x u) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x u) / √(wedgeNormSq x u)) •
                euclideanWedge x u)) :=
  fourierBesselExponential_besselJ hm hw

/-- **[Som08, (i)], p. 695**: the Bessel-exponential is a right monogenic analogue of
`exp(⟨x, u⟩)`: `E(x, u) ∂ᵤ = 0`, and `∂ₓ E(x, u) = 0`. -/
theorem bessel_exponential_monogenic {m : ℕ} (hm : 2 ≤ m) (x u : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordCoordMul (fderiv ℝ (fun η => fourierBesselExponential m x η) u (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) = 0 ∧
      ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y => fourierBesselExponential m y u) x (unitVec j)) = 0 :=
  ⟨sum_cliffordCoordMul_fderiv_fourierBesselExponential_right hm x u,
    sum_cliffordMulC_fderiv_fourierBesselExponential_left hm u x⟩

/-- **[Som08, (ii)], p. 695**: the Fischer-exponential, `exp(⟨x, u⟩) = ∑ₖ xᵏ Eₖ(x, u) uᵏ`, in
degree `n`: `⟨x, u⟩ⁿ/n! = ∑_{k ≤ n} xᵏ E_{n,k}(x, u) uᵏ`. -/
theorem fischer_exponential {m : ℕ} (hm : 0 < m) (n : ℕ) (x u : Fin m → ℝ) :
    algebraMap ℝ (EuclideanCliffordAlgebra m) ((∑ i, u i * x i) ^ n / n.factorial) =
      ∑ k ∈ range (n + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ k *
        fischerExpComponent m n k x u * CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ k :=
  inner_pow_div_factorial_eq_sum_fischerExpComponent hm n x u

/-- **[Som08, (ii)], p. 695**: `∂ₓ Eₖ(x, u) = Eₖ(x, u) ∂ᵤ = 0`: for every `u`, `x ↦ E_{n,k}(x, u)` is
a left monogenic polynomial, for every `x`, `u ↦ E_{n,k}(x, u)` a right monogenic one. -/
theorem fischer_exponential_monogenic {m : ℕ} (hm : 0 < m) (n k : ℕ) (x u : Fin m → ℝ) :
    (∃ P ∈ homogeneousMonogenicSubmodule m (n - k),
      (fun x => fischerExpComponent m n k x u) = cliffordPolynomialRealize m P) ∧
    (∃ P ∈ homogeneousRightMonogenicSubmodule m (n - k),
      (fun u => fischerExpComponent m n k x u) = cliffordPolynomialRealize m P) :=
  fischerExpComponent_bimonogenic hm n k x u

/-- **[Som08], p. 695**: "putting `E(x, u) = E₀(x, u)`, the function `u → E(x, u)` is right
monogenic": `E_{n,0}(x, u) = E_n(x, u)`, and `u ↦ E_n(x, u)` is the right monogenic `Q̄_x`. -/
theorem fischer_exponential_zero {m : ℕ} (hm : 0 < m) (n : ℕ) (x : Fin m → ℝ) :
    (fun u => fischerExpComponent m n 0 x u) =
        cliffordPolynomialRealize m (polynomialCliffordConj (fischerExpKernel m n x)) ∧
      polynomialCliffordConj (fischerExpKernel m n x) ∈ homogeneousRightMonogenicSubmodule m n := by
  refine ⟨funext fun u => ?_, (fischerExpKernel_bimonogenic hm n x x).2.1⟩
  rw [fischerExpComponent_zero, ← (fischerExpKernel_bimonogenic hm n x u).2.2]

/-- **[Som08], p. 695**: the Fourier–Borel transform `𝓕(G)(x) = G_u[exp(⟨x, u⟩)]`, in degree `d`:
`F_d(G)(x) = G_u[⟨x, u⟩ᵈ/d!]`. -/
theorem fourier_borel {m : ℕ}
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (d : ℕ) (x : Fin m → ℝ) :
    cliffordPolynomialRealize m (fourierBorelPolynomial G d) x = G (cliffordInnerPowerKernel m d x) :=
  cliffordPolynomialRealize_fourierBorelPolynomial G d x

/-- **[Som08], p. 696**: `∂ₓ G_u[E(x, u)] = G_u[∂ₓE(x, u)] = 0`: `x ↦ G_u[E_d(x, u)]` is a left
monogenic polynomial. -/
theorem fourier_borel_monogenic {m : ℕ} (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) (d : ℕ) :
    ∃ P ∈ homogeneousMonogenicSubmodule m d,
      ∀ x, G (polynomialCliffordConj (fischerExpKernel m d x)) = cliffordPolynomialRealize m P x :=
  exists_monogenic_apply_fischerExp hm G d

/-- **[Som08], p. 696**: `M'_r(K) = 𝒜'(K)/∂ᵤ𝒜'(K)`; "an analytic functional vanishes on the space
of monogenic functions if and only if it has the form `∂ᵤG`". -/
theorem annihilator {m : ℕ} (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    (∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d, G d f = 0) ↔
      ∃ H : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
        ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, G d p = functionalDirac H d p :=
  forall_rightMonogenic_eq_zero_iff hm G

/-- **[Som08], p. 696**: the right Fischer decomposition `f(u) = ∑ₖ fₖ(u) uᵏ`, `fₖ(u) ∂ᵤ = 0`,
"leading to the formula" `G[f] = ∑ₖ G[fₖ(u) uᵏ]`. -/
theorem right_fischer {m : ℕ} (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    {d : ℕ} {f : CliffordPolynomial m} (hf : f ∈ homogeneousCliffordSubmodule m d) :
    ∃ g : ℕ → CliffordPolynomial m, (∀ k, g k ∈ homogeneousRightMonogenicSubmodule m (d - k)) ∧
      f = ∑ k ∈ range (d + 1), polynomialRightPositionPowerLinearMap k (g k) ∧
      G f = ∑ k ∈ range (d + 1), G (polynomialRightPositionPowerLinearMap k (g k)) :=
  rightFischer_apply hm G hf

/-- **[Som08], p. 696**: the monogenic part: there is `G₁` such that `M(G) = G − ∂ᵤG₁` vanishes on
all functions of the form `f(u)u`. -/
theorem monogenic_part {m : ℕ} (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    ∃ G₁ : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
      ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
        G (d + 1) (polynomialRightPosition f) -
          functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0 :=
  exists_monogenicPart hm G

/-- **[Som08], p. 696**: the functional `G₁` of the monogenic part is uniquely determined. -/
theorem monogenic_part_unique {m : ℕ} (hm : 0 < m)
    (G G₁ G₁' : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (h₁ : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0)
    (h₁' : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁' (d + 1) (polynomialRightPosition f) = 0)
    (j : ℕ) {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m j) :
    G₁ j p = G₁' j p :=
  monogenicPart_unique hm G G₁ G₁' h₁ h₁' j hp

/-- **[Som08], p. 696**: the dual Fischer decomposition `G = ∑ₖ ∂ᵤᵏ Mₖ(G)`, every `Mₖ(G)` vanishing
on all functions of the form `f(u)u`. -/
theorem dual_fischer {m : ℕ} (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    (∀ k d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      dualFischerComponent G k (d + 1) (polynomialRightPosition f) = 0) ∧
    (∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d,
      G d p = ∑ k ∈ range (d + 1), (functionalDirac^[k] (dualFischerComponent G k)) d p) :=
  dualFischer_decomposition hm G

/-- **[Som08], p. 696**: the abstract's "unique decomposition": the `Mₖ(G)` of the dual Fischer
decomposition are unique. -/
theorem dual_fischer_unique {m : ℕ} (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (M : ℕ → ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (hvan : ∀ k d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      M k (d + 1) (polynomialRightPosition f) = 0)
    (hsum : ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d,
      G d p = ∑ k ∈ range (d + 1), (functionalDirac^[k] (M k)) d p)
    (k j : ℕ) {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m j) :
    M k j p = dualFischerComponent G k j p :=
  dualFischer_unique hm G M hvan hsum k j hp

/-- **[Som08], p. 696**: `𝓕[M(G)](x) = M(G)_u[exp(⟨x, u⟩)] = M(G)_u[E(x, u)] = G_u[E(x, u)]`, in
degree `d`, for `M(G) = G − ∂ᵤG₁` vanishing on all `f(u)u`. -/
theorem fourier_borel_monogenic_part {m : ℕ} (hm : 0 < m)
    (G G₁ : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (h₁ : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0)
    (d : ℕ) (x : Fin m → ℝ) :
    cliffordPolynomialRealize m (fourierBorelPolynomial (G d - functionalDirac G₁ d) d) x =
        (G d - functionalDirac G₁ d) (cliffordInnerPowerKernel m d x) ∧
      (G d - functionalDirac G₁ d) (cliffordInnerPowerKernel m d x) =
        (G d - functionalDirac G₁ d) (polynomialCliffordConj (fischerExpKernel m d x)) ∧
      (G d - functionalDirac G₁ d) (polynomialCliffordConj (fischerExpKernel m d x)) =
        G d (polynomialCliffordConj (fischerExpKernel m d x)) :=
  fourierBorel_monogenicPart hm G G₁ h₁ d x

/-- **[Som08], p. 696**, towards `M'_r(K) = 𝒜'(K)/∂ᵤ𝒜'(K)` Hausdorff: a pointwise limit on the polynomials
of functionals `∂ᵤHᵢ` is some `∂ᵤH`; the carrier `K` of the primitive is neither asked nor shown. -/
theorem annihilator_closed {m : ℕ} (hm : 0 < m) {ι : Type*} {l : Filter ι} [l.NeBot]
    {Gs : ι → ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hlim : ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, Filter.Tendsto
      (fun i => euclideanCliffordCoordinateEquiv m (Gs i d p)) l
        (nhds (euclideanCliffordCoordinateEquiv m (G d p))))
    (hGs : ∀ i, ∃ H : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m]
        EuclideanCliffordAlgebra m,
      ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, Gs i d p = functionalDirac H d p) :
    ∃ H : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
      ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, G d p = functionalDirac H d p :=
  exists_functionalDirac_of_tendsto hm hlim hGs

/-- **[Som08, (ii)], p. 695, as a convergent series**: `Eₖ(x, u) = ∑ₙ E_{n,k}(x, u)` converges, and
`exp(⟨x, u⟩) = ∑ₖ xᵏ Eₖ(x, u) uᵏ`, in the Clifford coordinates. -/
theorem fischer_exponential_series {m : ℕ} (hm : 0 < m) (x u : EuclideanPoint m) :
    (∀ k, HasSum (fun j => euclideanCliffordCoordinateEquiv m (fischerExpComponent m (k + j) k x u))
      (euclideanCliffordCoordinateEquiv m (fischerExpSeries m k x u))) ∧
    HasSum (fun k => euclideanCliffordCoordinateEquiv m
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ k * fischerExpSeries m k x u *
          CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ k))
      (euclideanCliffordCoordinateEquiv m
        (algebraMap ℝ (EuclideanCliffordAlgebra m) (Real.exp (∑ i, u i * x i)))) :=
  ⟨fun k => hasSum_fischerExpSeries hm k x u, hasSum_fischerExpSeries_exp hm x u⟩

/-- **[Som08], p. 695, as a convergent series**: for `G` of exponential type `R`,
`𝓕(G)(x) = G_u[exp(⟨x, u⟩)] = ∑_d G_u[⟨x, u⟩ᵈ/d!]` converges, with `|𝓕(G)(x)| ≤ C e^{R|x|}`. -/
theorem fourier_borel_series {m : ℕ} {R C : ℝ}
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : IsFischerExpType R C G) (x : EuclideanPoint m) :
    HasSum (fun d => euclideanCliffordCoordinateEquiv m
        (cliffordPolynomialRealize m (fourierBorelPolynomial (G d) d) x))
      (euclideanCliffordCoordinateEquiv m (fourierBorelSeries G x)) ∧
    ‖euclideanCliffordCoordinateEquiv m (fourierBorelSeries G x)‖ ≤
      C * Real.exp (R * euclideanNorm x) :=
  ⟨hasSum_fourierBorelSeries hG x, norm_fourierBorelSeries_le hG x⟩

/-- **[Som08], p. 696, as a convergent series**: "the Fourier–Borel transform maps monogenic
functionals into left monogenic functions that will satisfy some exponential estimate": for `G` of
exponential type `R`, `G_u[E(x, u)] = ∑_d G_u[E_d(x, u)]` converges, `|G_u[E(x, u)]| ≤ C e^{R|x|}`,
and for the monogenic part `M(G) = G − ∂ᵤG₁` the series `𝓕[M(G)](x) = ∑_d M(G)_u[⟨x, u⟩ᵈ/d!]`
converges to it. -/
theorem fourier_borel_monogenic_part_series {m : ℕ} (hm : 0 < m) {R C : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R)
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : IsFischerExpType R C G)
    (G₁ : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (h₁ : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0)
    (x : EuclideanPoint m) :
    ‖∑' d, euclideanCliffordCoordinateEquiv m
        (G d (polynomialCliffordConj (fischerExpKernel m d x)))‖ ≤
      C * Real.exp (R * euclideanNorm x) ∧
    HasSum (fun d => euclideanCliffordCoordinateEquiv m (cliffordPolynomialRealize m
        (fourierBorelPolynomial (G d - functionalDirac G₁ d) d) x))
      (∑' d, euclideanCliffordCoordinateEquiv m
        (G d (polynomialCliffordConj (fischerExpKernel m d x)))) :=
  ⟨(summable_apply_fischerExp hm hG hC hR x).2,
    hasSum_fourierBorel_monogenicPart hm hG hC hR G₁ h₁ x⟩

/-- **[Som08], p. 696, the dual Fischer decomposition as a convergent series**: for `G` of
exponential type `R`, `G[f] = ∑ₖ (∂ᵤᵏ Mₖ(G))[f]` for every `f = ∑_d f_d` with
`∑_d (d + 1) Rᵈ ‖f_d‖/√d! < ∞`, each functional acting on `f` by the series in the degree. -/
theorem dual_fischer_series {m : ℕ} (hm : 0 < m) {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : IsFischerExpType R C G) {f : ℕ → CliffordPolynomial m}
    (hf : ∀ d, f d ∈ homogeneousCliffordSubmodule m d)
    (hsum : Summable fun d : ℕ =>
      ((d : ℝ) + 1) * (R ^ d * (√(fischerScalarForm m (f d) (f d)) / √(d.factorial : ℝ)))) :
    HasSum (fun k => ∑' d, euclideanCliffordCoordinateEquiv m
        ((functionalDirac^[k] (dualFischerComponent G k)) d (f d)))
      (∑' d, euclideanCliffordCoordinateEquiv m (G d (f d))) :=
  hasSum_dualFischer hm hG hC hR hf hsum

/-- **[Som08, (ii)], p. 695, `∂ₓEₖ(x, u) = Eₖ(x, u)∂ᵤ = 0` for the sums**: `x ↦ Eₖ(x, u)` is a
left monogenic function and `u ↦ Eₖ(x, u)` a right monogenic one on `ℝ^m`, `m ≥ 2`. -/
theorem fischer_exponential_monogenic_series {m : ℕ} (hm : 2 ≤ m) (k : ℕ)
    (x u : EuclideanPoint m) :
    SmoothMonogenic (fun y => fischerExpSeries m k y u) ∧
      SmoothRightMonogenicOnNhd (fun v => fischerExpSeries m k x v) Set.univ :=
  ⟨smoothMonogenic_fischerExpSeries hm k u, smoothRightMonogenicOnNhd_fischerExpSeries hm k x⟩

/-- **[Som08], p. 696, `∂ₓ G_u[E(x, u)] = 0` for the sum**: for `G` of exponential type `R`, the
Fourier–Borel transform `x ↦ G_u[E(x, u)]` is a left monogenic function on `ℝ^m`, `m ≥ 2`, with
`|G_u[E(x, u)]| ≤ C e^{R|x|}`. -/
theorem fourier_borel_monogenic_series {m : ℕ} (hm : 2 ≤ m) {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : IsFischerExpType R C G) :
    SmoothMonogenic (fischerFourierBorel G) ∧ ∀ x, ‖euclideanCliffordCoordinateEquiv m
      (fischerFourierBorel G x)‖ ≤ C * Real.exp (R * euclideanNorm x) :=
  ⟨smoothMonogenic_fischerFourierBorel hm hG hC hR,
    fun x => (hasSum_fischerFourierBorel (by omega) hG hC hR x).2⟩

/-- **[Som08], p. 696, `M'_r(K) = 𝒜'(K)/∂ᵤ𝒜'(K)` topologically**: a functional on the right
monogenics of exponential type `(R, C)` is the restriction of a monogenic functional (vanishing on
all `f(u)u`) of exponential type `(R, c_m C)`. -/
theorem topological_isomorphism {m : ℕ} (hm : 0 < m) {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (T : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (hT : ∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d,
      ‖euclideanCliffordCoordinateEquiv m (T d f)‖ ≤
        C * (R ^ d * (√(fischerScalarForm m f f) / √(d.factorial : ℝ)))) :
    ∃ G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
      IsFischerExpType R (fischerPairingConst m * C) G ∧
      (∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d, G d f = T d f) ∧
      ∀ d f, G d (polynomialRightPosition f) = 0 :=
  exists_monogenic_extension hm hC hR T hT

/-- **[Som08], p. 696, the monogenic functionals and the left monogenic functions**: the transform
of `G` of exponential type `(R, C)` is `G_u[E(x, u)] = ∑_d g_d(x)` with `g_d ∈ M_d`,
`‖g_d‖ ≤ C Rᵈ/√d!`. -/
theorem fourier_borel_monogenic_estimate {m : ℕ} (hm : 0 < m) {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : IsFischerExpType R C G) (x : EuclideanPoint m) :
    HasSum (fun d => euclideanCliffordCoordinateEquiv m
        (cliffordPolynomialRealize m (monogenicTransformPolynomial (G d) d) x))
      (euclideanCliffordCoordinateEquiv m (fischerFourierBorel G x)) ∧
    ∀ d, monogenicTransformPolynomial (G d) d ∈ homogeneousMonogenicSubmodule m d ∧
      √(fischerScalarForm m (monogenicTransformPolynomial (G d) d)
        (monogenicTransformPolynomial (G d) d)) ≤ C * (R ^ d / √(d.factorial : ℝ)) :=
  hasSum_fischerFourierBorel_monogenicTransform hm hG hC hR x

/-- **[Som08], p. 696, onto**: every left monogenic series `∑_d g_d`, `g_d ∈ M_d`,
`‖g_d‖ ≤ C Rᵈ/√d!`, is the transform of the monogenic functional `⟨·‾, g_d⟩` of exponential type
`(R, c_m C)`. -/
theorem fourier_borel_surjective {m : ℕ} (hm : 0 < m) {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {g : ℕ → CliffordPolynomial m} (hg : ∀ d, g d ∈ homogeneousMonogenicSubmodule m d)
    (hgb : ∀ d, √(fischerScalarForm m (g d) (g d)) ≤ C * (R ^ d / √(d.factorial : ℝ)))
    (x : EuclideanPoint m) :
    IsFischerExpType R (fischerPairingConst m * C) (fun d => fischerFunctional (g d)) ∧
      (∀ d f, fischerFunctional (g d) (polynomialRightPosition f) = 0) ∧
      HasSum (fun d => euclideanCliffordCoordinateEquiv m (cliffordPolynomialRealize m (g d) x))
        (euclideanCliffordCoordinateEquiv m
          (fischerFourierBorel (fun d => fischerFunctional (g d)) x)) :=
  fischerFourierBorel_fischerFunctional hm hC hR hg hgb x

/-- **[Som08], p. 696, one-to-one on `M'_r`**: a functional of exponential type whose transform
`G_u[E(x, u)]` vanishes identically vanishes on the right monogenics, i.e. has the form `∂ᵤH`. -/
theorem fourier_borel_injective {m : ℕ} (hm : 0 < m) {R C : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : IsFischerExpType R C G) (h0 : ∀ x, fischerFourierBorel G x = 0) :
    ∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d, G d f = 0 :=
  forall_rightMonogenic_eq_zero_of_fischerFourierBorel_eq_zero hm hG hC hR h0

/-- **[Som08], p. 695, `G ∈ 𝒜'(K)` for a compact `K ⊂ ℝ^m`**: a functional bounded by
`C sup_K |p|` on the polynomials is of exponential type `R` for some `R ≥ 0` with `K ⊆ B̄(0, R)`. -/
theorem compact_carrier {m : ℕ} {K : Set (EuclideanPoint m)} (hK : IsCompact K) {C : ℝ}
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, ∀ M : ℝ,
      (∀ u ∈ K, ‖euclideanCliffordCoordinateEquiv m (cliffordPolynomialRealize m p u)‖ ≤ M) →
        ‖euclideanCliffordCoordinateEquiv m (G d p)‖ ≤ C * M) :
    ∃ R, 0 ≤ R ∧ (∀ u ∈ K, euclideanNorm u ≤ R) ∧ IsFischerExpType R C G :=
  exists_isFischerExpType_of_compactBound hK hG

/-- **[Som08], p. 696, `G[f] = ∑ₖ G[∂ᵤᵏMₖ(G)][f]` for `f ∈ 𝒜`**: for `F` holomorphic on the closed
polydisc `D̄(0, ρ)`, `|F| ≤ M` there, and `0 ≤ R < ρ`, the homogeneous parts `f_d` of its real
Taylor series sum to `Re F` on the real points of the open polydisc, and the dual Fischer
decomposition `G[f] = ∑ₖ (∂ᵤᵏ Mₖ(G))[f]` converges for every `G` of exponential type `R`. -/
theorem dual_fischer_holomorphic {m : ℕ} (hm : 0 < m) {R C ρ M : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hRρ : R < ρ)
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    (hG : IsFischerExpType R C G) {F : (Fin m → ℂ) → (Finset (Fin m) → ℂ)}
    (hF : DifferentiableOn ℂ F (closedPolydisc 0 fun _ => ρ))
    (hM : ∀ ξ ∈ closedPolydisc 0 (fun _ => ρ), ‖F ξ‖ ≤ M) :
    (∀ x : EuclideanPoint m, (∀ j, |x j| < ρ) →
      HasSum (fun d => euclideanCliffordCoordinateEquiv m (cliffordPolynomialRealize m
          (coeffHomogeneousPart (holomorphicCliffordCoeff F) d) x))
        (fun S => (F (fun j => (x j : ℂ)) S).re)) ∧
    HasSum (fun k => ∑' d, euclideanCliffordCoordinateEquiv m
        ((functionalDirac^[k] (dualFischerComponent G k)) d
          (coeffHomogeneousPart (holomorphicCliffordCoeff F) d)))
      (∑' d, euclideanCliffordCoordinateEquiv m
        (G d (coeffHomogeneousPart (holomorphicCliffordCoeff F) d))) :=
  have h := fischerSummable_of_holomorphic (hR.trans_lt hRρ) hR hRρ hF hM
  ⟨h.2, hasSum_dualFischer hm hG hC hR (coeffHomogeneousPart_mem _) h.1⟩

/-- **[Som08], p. 695**, the representation 1. quoted from [DB80]: a functional on the entire
monogenic functions, bounded by `sup_K |f|`, is `T f = ∫ w f` for a smooth `w` with compact support. -/
theorem representation_smooth {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K)
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hTadd : ∀ f ∈ ckPolymonogenicSet 0 Set.univ, ∀ g ∈ ckPolymonogenicSet 0 Set.univ,
      T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f ∈ ckPolymonogenicSet 0 Set.univ, ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ}
    (hC : ∀ f ∈ ckPolymonogenicSet 0 Set.univ, ∀ M : ℝ,
      (∀ x ∈ K, ‖euclideanCliffordCoordinateEquiv n (f x)‖ ≤ M) →
        ‖euclideanCliffordCoordinateEquiv n (T f)‖ ≤ C * M) :
    ∃ w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiff ℝ (⊤ : ℕ∞) (fun y => euclideanCliffordCoordinateEquiv n (w y)) ∧ HasCompactSupport w ∧
        ∀ f ∈ ckPolymonogenicSet 0 Set.univ, euclideanCliffordCoordinateEquiv n (T f) =
          ∫ t, euclideanCliffordCoordinateEquiv n (w t * f t) :=
  let ⟨w, h1, h2, _, h4⟩ := exists_smooth_hasCompactSupport_representation hn 0 hK isOpen_univ
    (Set.subset_univ K) hTadd hTmul hC
  ⟨w, h1, h2, h4⟩

/-- **[Som08], p. 695**, the representation 2. quoted from [DB80, Proposition 3.1]: a functional
on the entire monogenic functions, bounded by `sup_K |f|`, is `T f = ∫ dμ f` for an `A`-valued
measure `μ` carried by `K`. -/
theorem representation_measure {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K)
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hTadd : ∀ f ∈ ckPolymonogenicSet 0 Set.univ, ∀ g ∈ ckPolymonogenicSet 0 Set.univ,
      T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f ∈ ckPolymonogenicSet 0 Set.univ, ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ}
    (hC : ∀ f ∈ ckPolymonogenicSet 0 Set.univ, ∀ M : ℝ,
      (∀ x ∈ K, ‖euclideanCliffordCoordinateEquiv n (f x)‖ ≤ M) →
        ‖euclideanCliffordCoordinateEquiv n (T f)‖ ≤ C * M) :
    ∃ μp μm : Finset (Fin n) → MeasureTheory.Measure (EuclideanPoint (n + 1)),
      (∀ s, MeasureTheory.IsFiniteMeasure (μp s)) ∧ (∀ s, MeasureTheory.IsFiniteMeasure (μm s)) ∧
      (∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) ∧ ∀ f ∈ ckPolymonogenicSet 0 Set.univ,
        euclideanCliffordCoordinateEquiv n (T f) = ckMeasureIntegralRightCoords μp μm f :=
  let ⟨μp, μm, h1, h2, h3, h4, _⟩ := exists_ckMeasure_ckFantappiePairing_eq hn 0 hK isOpen_univ
    (Set.subset_univ K) hTadd hTmul hC
  ⟨μp, μm, h1, h2, h3, h4⟩

end CliffordAnalysis.Som08

