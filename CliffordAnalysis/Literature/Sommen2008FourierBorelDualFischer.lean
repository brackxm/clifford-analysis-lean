/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.DualFischer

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
  `𝒜(K)`, so the restriction determines the functional; the series `exp(⟨x, u⟩) = ∑_d ⟨x, u⟩ᵈ/d!`,
  `E = ∑_d E_d`, `Eₖ = ∑ₙ E_{n,k}`, `F(G) = ∑_d F_d(G)` and `G = ∑ₖ ∂ᵤᵏ Mₖ(G)` are taken term by
  term in the degree, their convergence for functionals of exponential type not being stated;
  the real and the complex readings (`𝒜'(K)`, `𝒪'(K)`) coincide on the polynomials;
* the topological isomorphisms `M'_r(K) = 𝒜'(K)/∂ᵤ𝒜'(K)` are stated in the form the paper gives
  them in words: a functional vanishes on the (right) monogenic functions iff it has the form
  `∂ᵤG`; the topology is not modelled;
* the sign of `∂ᵤG` is the distributional one, `(∂ᵤG)[f] = −G[f∂ᵤ]`, which the paper does not fix;
* the Bessel-exponential (i) is stated with values in `ℂ_m = ℂ ⊗ ℝ_m`
  (`fourierBesselExponential`, `cliffordC`), for `m ≥ 2` and `|x ∧ u| > 0`, where the closed form
  is defined; it is a different function from the Fischer-exponential (ii) (already in degree one
  their bimonogenic parts differ by the factor `m/(m − 1)`), both being "choices";
* not restated: the representations 1.–5. of the functionals on the entire right monogenic
  functions, quoted from [DB80] (R. Delanghe and F. Brackx, "Duality in hypercomplex function
  theory," *J. Funct. Anal.* 37, 1980), and the weighted spaces of M. Morimoto and K. Yoshino,
  which the paper mentions without statement.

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

end CliffordAnalysis.Som08
