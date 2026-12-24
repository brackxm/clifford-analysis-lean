/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxial

/-!
# [PS12]: Vekua-type systems related to two-sided monogenic functions

D. Peña Peña and F. Sommen, "Vekua-type systems related to two-sided monogenic functions,"
*Complex Analysis and Operator Theory* 6(2), 397–405, 2012, doi:10.1007/s11785-010-0127-9 (read in
the preprint arXiv:1002.2452v1, 8 pages; page numbers below are the preprint's).

The paper's claim-making displays and its two propositions, stated as the paper states them, each
proved by one declaration of the library. The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`);
`ℝ^{m+1} = ℝ × ℝᵐ` with `∂ₓ₀ + ∂ₓ` (`smoothCKDirac`), `∂ₓ` (`smoothCKSpatialDirac`, `smoothDirac`
on `ℝᵐ`), the right operators `smoothCKRightDirac`, `smoothRightDirac`, and the Euler operator
`∑ⱼ xⱼ∂ₓⱼ` (`smoothEuler`); `r = |x|`. A point `(x₀, r)` of the half plane `ℝ²₊` is a function
`Fin 2 → ℝ` (`radialPlanePoint x₀ r`), `∂ₓ₀`, `∂ᵣ` are `coordDeriv 0`, `coordDeriv 1`, and
`Ξ* = {x : (x₀, r) ∈ Ξ}` is `radialAxialDomain m Ξ`. A homogeneous two-sided monogenic `l`-vector
`Pₖ,ₗ` of degree `k` is `IsHomogeneousTwoSided k l P`; the axial function `(A + (x/r)B) Pₖ` of (1)
is `radialAxialMul m A B Pₖ`, and `F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` is
`twoSidedAxialMul m A B C D P`. The systems (5), (6) and the system of the coefficients of the power
series are `TwoSidedVekuaOn`, `TwoSidedBesselSystemOn`, `TwoSidedCoeffSystemOn`; `J_α` is
`besselJ α`, and a family `Z_α` with the recurrence relations of p. 3 at the order `α` is
`IsCylinderAt Z α`; `a₁`, `a₂`, `a₃` of p. 6 are `cylinderA₁ k m l Z`, `cylinderA₂ k m Z`,
`cylinderA₃ k m Z`. Two-sided monogenic in `Ω` is `SmoothCKMonogenicOnNhd F Ω` together with
`F(∂ₓ₀ + ∂ₓ) = 0` on `Ω`.

Where the formal statements depart from the paper:

* `Pₖ,ₗ` is a smooth function homogeneous of degree `k` for all real scalings (such a function is a
  polynomial); in the axial monogenic functions (1) of p. 2, `Pₖ` is smooth monogenic, homogeneous
  and not identically zero, and `m ≥ 1`;
* the displays of pp. 3–4 are stated for coefficients of class `C¹` on `Ξ`, the coefficients
  absent from a display being `0`, and with the products written `twoSidedAxialMul`;
* `B − C` is constant on a connected `Ξ`, and the conclusion `B = C` of p. 5 needs
  `(2k + m) + (−1)ˡ(2l − m) ≠ 0`, which holds for `k ≥ 1` but fails for `k = 0`, `l ∈ {0, m}`
  (`section_2_eq_printed`, an erratum);
* the Bessel function of the second kind is `besselY`, its definition
  `Y_ν(t) = lim_{μ→ν} (J_μ(t) cos μπ − J_{−μ}(t))/sin μπ` (the paper's [6]); the derivative
  `(t^{−α}Z_α)′` and Proposition 2 are also stated for every family `Z` with the recurrences at the
  orders `k + m/2`, `k + m/2 + 1`, and for `Z = C₁J`;
* the power series method of p. 7 is stated twice: from the system (5) written for the
  coefficients of `xⁿ₀/n!` (`TwoSidedCoeffSystemOn`, the comparison of coefficients), and for the
  `x₀`-Taylor coefficients `A_{j,n}(r) = ∂ⁿₓ₀Aⱼ(0, r)` of a smooth solution of (5), whose initial
  values are those of the paper; the recurrence for `A_{2,n+1}` asks the `A_{2,n}′` to be
  differentiable, and the closed form asks `A_{2,0}`, `A_{2,1}` to be smooth.

This file is [PS12]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.PS12

/-! ## §1 -/

/-- **[PS12, p. 2]**: if `(A + (x/r)B) Pₖ`, `Pₖ` homogeneous monogenic of degree `k`, is
monogenic in `Ξ*`, then `A` and `B` satisfy the Vekua-type system
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`. -/
theorem section_1_vekua {m k : ℕ} (hm : 1 ≤ m) {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : SmoothMonogenic P) (hhom : ∀ (s : ℝ) (x : EuclideanPoint m), P (s • x) = s ^ k • P x)
    (hP0 : P ≠ 0) {A B : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (hF : ∀ p ∈ radialAxialDomain m Ξ, smoothCKDirac (radialAxialMul m A B P) p = 0) :
    ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + m - 1) / t 1 * B t ∧
      coordDeriv 0 B t + coordDeriv 1 A t = 0 :=
  vekua_of_smoothCKDirac_radialAxialMul_eq_zero hm hΞ hpos hP hhom hP0 hA hB hF

/-! ## §2 -/

/-- **[PS12, (2)], p. 3**: `∂ₓ(x f) = −m f − 2 ∑ⱼ xⱼ(∂ₓⱼ f) − x(∂ₓ f)`. -/
theorem equation_2 {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * f y) x =
      -(m : ℝ) • f x - (2 : ℝ) • smoothEuler f x -
        CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothDirac f x :=
  smoothDirac_ι_mul_eq hf

/-- **[PS12, (2)], p. 3**, on the right: `(f x)∂ₓ = −m f − 2 ∑ⱼ xⱼ(∂ₓⱼ f) − (f ∂ₓ) x`. -/
theorem equation_2_right {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => f y * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      -(m : ℝ) • f x - (2 : ℝ) • smoothEuler f x -
        smoothRightDirac f x * CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  smoothRightDirac_mul_ι_eq hf

/-- **[PS12, p. 3]**: the recurrence relations `(2α/t) J_α(t) = J_{α−1}(t) + J_{α+1}(t)`,
`2J_α′(t) = J_{α−1}(t) − J_{α+1}(t)`, for every order `α`, `t > 0`. -/
theorem section_2_bessel_recurrence {α t : ℝ} (ht : 0 < t) :
    2 * α / t * besselJ α t = besselJ (α - 1) t + besselJ (α + 1) t ∧
      HasDerivAt (besselJ α) ((besselJ (α - 1) t - besselJ (α + 1) t) / 2) t :=
  isCylinderAt_besselJ_of_real α t ht

/-- **[PS12, p. 3]**: `Y_α = lim_{μ→α} (J_μ cos μπ − J_{−μ})/sin μπ` satisfies the same recurrence
relations, for every order `α`, `t > 0`. -/
theorem section_2_besselY_recurrence {α t : ℝ} (ht : 0 < t) :
    2 * α / t * besselY α t = besselY (α - 1) t + besselY (α + 1) t ∧
      HasDerivAt (besselY α) ((besselY (α - 1) t - besselY (α + 1) t) / 2) t :=
  isCylinderAt_besselY α t ht

/-- **[PS12, p. 3]**: on account of the recurrence relations, `(t^{−α} Z_α(t))′ = −t^{−α} Z_{α+1}(t)`. -/
theorem section_2_bessel_derivative {Z : ℝ → ℝ → ℝ} {α t : ℝ} (hZ : IsCylinderAt Z α)
    (ht : 0 < t) :
    HasDerivAt (fun s => s ^ (-α) * Z α s) (-(t ^ (-α) * Z (α + 1) t)) t :=
  hZ.hasDerivAt_rpow_neg_mul ht

/-- **[PS12, p. 3]**: `∂ₓA = (∂ᵣA/r) x`. -/
theorem section_2_dirac_radial {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {A : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothCKSpatialDirac
        (fun q => A (radialPlanePoint q.1 (Real.sqrt (euclideanNormSq q.2))) •
          (1 : EuclideanCliffordAlgebra m)) p =
      (1 / Real.sqrt (euclideanNormSq p.2) *
        coordDeriv 1 A (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2)))) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) p.2 :=
  smoothCKSpatialDirac_radial hΞ hpos hA hp

/-- **[PS12, p. 3]**: `∂ₓ(A Pₖ,ₗ) = (∂ᵣA/r) x Pₖ,ₗ`. -/
theorem section_2_dirac_A {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {A : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m A 0 0 0 P))
      (twoSidedAxialMul m 0 (fun t => 1 / t 1 * coordDeriv 1 A t) 0 0 P)
      (radialAxialDomain m Ξ) :=
  smoothCKSpatialDirac_twoSidedAxialMul_A hΞ hpos hP hA

/-- **[PS12, p. 4]**: `∂ₓ(B x Pₖ,ₗ) = −((2k + m)B + r∂ᵣB) Pₖ,ₗ`. -/
theorem section_2_dirac_B {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {B : (Fin 2 → ℝ) → ℝ} (hB : ContDiffOn ℝ 1 B Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 B 0 0 P))
      (twoSidedAxialMul m (fun t => -((2 * k + m : ℝ) * B t + t 1 * coordDeriv 1 B t)) 0 0 0 P)
      (radialAxialDomain m Ξ) :=
  smoothCKSpatialDirac_twoSidedAxialMul_B hΞ hpos hP hB

/-- **[PS12, p. 4]**: for an `l`-vector valued `Pₖ,ₗ`, `∑ⱼ eⱼ Pₖ,ₗ eⱼ = (−1)ˡ(2l − m) Pₖ,ₗ`. -/
theorem section_2_sum_gen {m k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) (x : EuclideanPoint m) :
    ∑ j, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j) * P x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j) =
      ((-1 : ℝ) ^ l * (2 * l - m : ℝ)) • P x :=
  hP.sum_gen_mul_mul_gen x

/-- **[PS12, p. 4]**: `∂ₓ(Pₖ,ₗ x) = (−1)ˡ(2l − m) Pₖ,ₗ`. -/
theorem section_2_dirac_P_x {m k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) (x : EuclideanPoint m) :
    smoothDirac (fun y => P y * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      ((-1 : ℝ) ^ l * (2 * l - m : ℝ)) • P x :=
  hP.smoothDirac_mul_ι x

/-- **[PS12, p. 4]**: `∂ₓ(C Pₖ,ₗ x) = (−1)ˡ(2l − m) C Pₖ,ₗ + (∂ᵣC/r) x Pₖ,ₗ x`. -/
theorem section_2_dirac_C {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {C : (Fin 2 → ℝ) → ℝ} (hC : ContDiffOn ℝ 1 C Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 0 C 0 P))
      (twoSidedAxialMul m (fun t => (-1) ^ l * (2 * l - m : ℝ) * C t) 0 0
        (fun t => 1 / t 1 * coordDeriv 1 C t) P)
      (radialAxialDomain m Ξ) :=
  smoothCKSpatialDirac_twoSidedAxialMul_C hΞ hpos hP hC

/-- **[PS12, p. 4]**: `∂ₓ(D x Pₖ,ₗ x) = (−1)^{l+1}(2l − m) D x Pₖ,ₗ
− ((2k + m + 2)D + r∂ᵣD) Pₖ,ₗ x`. -/
theorem section_2_dirac_D {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {D : (Fin 2 → ℝ) → ℝ} (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 0 0 D P))
      (twoSidedAxialMul m 0 (fun t => (-1) ^ (l + 1) * (2 * l - m : ℝ) * D t)
        (fun t => -((2 * k + m + 2 : ℝ) * D t + t 1 * coordDeriv 1 D t)) 0 P)
      (radialAxialDomain m Ξ) :=
  smoothCKSpatialDirac_twoSidedAxialMul_D hΞ hpos hP hD

/-- **[PS12, p. 4], before (3)**: `(∂ₓ₀ + ∂ₓ)F` for `F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x`,
the coefficients being the left sides minus the right sides of (3). -/
theorem equation_3_dirac {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKDirac (twoSidedAxialMul m A B C D P))
      (twoSidedAxialMul m
        (fun t => coordDeriv 0 A t - t 1 * coordDeriv 1 B t -
          ((2 * k + m : ℝ) * B t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * C t))
        (fun t => coordDeriv 0 B t + 1 / t 1 * coordDeriv 1 A t -
          (-1) ^ l * (2 * l - m : ℝ) * D t)
        (fun t => coordDeriv 0 C t - t 1 * coordDeriv 1 D t - (2 * k + m + 2 : ℝ) * D t)
        (fun t => coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 C t) P)
      (radialAxialDomain m Ξ) :=
  smoothCKDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD

/-- **[PS12, (3)], p. 4**: `F` is left monogenic if
`∂ₓ₀A − r∂ᵣB = (2k + m)B + (−1)^{l+1}(2l − m)C`, `∂ₓ₀B + (1/r)∂ᵣA = (−1)ˡ(2l − m)D`,
`∂ₓ₀C − r∂ᵣD = (2k + m + 2)D`, `∂ₓ₀D + (1/r)∂ᵣC = 0`. -/
theorem equation_3 {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - t 1 * coordDeriv 1 B t =
      (2 * k + m : ℝ) * B t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * C t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 0 B t + 1 / t 1 * coordDeriv 1 A t =
      (-1) ^ l * (2 * l - m : ℝ) * D t)
    (e₃ : ∀ t ∈ Ξ, coordDeriv 0 C t - t 1 * coordDeriv 1 D t = (2 * k + m + 2 : ℝ) * D t)
    (e₄ : ∀ t ∈ Ξ, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 C t = 0) :
    SmoothCKMonogenicOnNhd (twoSidedAxialMul m A B C D P) (radialAxialDomain m Ξ) :=
  smoothCKMonogenicOnNhd_twoSidedAxialMul hΞ hpos hP hA hB hC hD ⟨e₁, e₂, e₃, e₄⟩

/-- **[PS12, p. 4]**: `(A Pₖ,ₗ)∂ₓ = (∂ᵣA/r) Pₖ,ₗ x`. -/
theorem section_2_right_dirac_A {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {A : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m A 0 0 0 P (p.1, x)) p.2 =
      twoSidedAxialMul m 0 0 (fun t => 1 / t 1 * coordDeriv 1 A t) 0 P p :=
  smoothRightDirac_twoSidedAxialMul_A hΞ hpos hP hA hp

/-- **[PS12, p. 4]**: `(B x Pₖ,ₗ)∂ₓ = (−1)ˡ(2l − m) B Pₖ,ₗ + (∂ᵣB/r) x Pₖ,ₗ x`. -/
theorem section_2_right_dirac_B {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {B : (Fin 2 → ℝ) → ℝ} (hB : ContDiffOn ℝ 1 B Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m 0 B 0 0 P (p.1, x)) p.2 =
      twoSidedAxialMul m (fun t => (-1) ^ l * (2 * l - m : ℝ) * B t) 0 0
        (fun t => 1 / t 1 * coordDeriv 1 B t) P p :=
  smoothRightDirac_twoSidedAxialMul_B hΞ hpos hP hB hp

/-- **[PS12, p. 4]**: `(C Pₖ,ₗ x)∂ₓ = −((2k + m)C + r∂ᵣC) Pₖ,ₗ`. -/
theorem section_2_right_dirac_C {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {C : (Fin 2 → ℝ) → ℝ} (hC : ContDiffOn ℝ 1 C Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m 0 0 C 0 P (p.1, x)) p.2 =
      twoSidedAxialMul m (fun t => -((2 * k + m : ℝ) * C t + t 1 * coordDeriv 1 C t)) 0 0 0 P p :=
  smoothRightDirac_twoSidedAxialMul_C hΞ hpos hP hC hp

/-- **[PS12, p. 4]**: `(D x Pₖ,ₗ x)∂ₓ = −((2k + m + 2)D + r∂ᵣD) x Pₖ,ₗ
+ (−1)^{l+1}(2l − m) D Pₖ,ₗ x`. -/
theorem section_2_right_dirac_D {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {D : (Fin 2 → ℝ) → ℝ} (hD : ContDiffOn ℝ 1 D Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m 0 0 0 D P (p.1, x)) p.2 =
      twoSidedAxialMul m 0 (fun t => -((2 * k + m + 2 : ℝ) * D t + t 1 * coordDeriv 1 D t))
        (fun t => (-1) ^ (l + 1) * (2 * l - m : ℝ) * D t) 0 P p :=
  smoothRightDirac_twoSidedAxialMul_D hΞ hpos hP hD hp

/-- **[PS12, p. 4], before (4)**: `F(∂ₓ₀ + ∂ₓ)`, the coefficients being the left sides minus the
right sides of (4). -/
theorem equation_4_dirac {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKRightDirac (twoSidedAxialMul m A B C D P))
      (twoSidedAxialMul m
        (fun t => coordDeriv 0 A t - t 1 * coordDeriv 1 C t -
          ((2 * k + m : ℝ) * C t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * B t))
        (fun t => coordDeriv 0 B t - t 1 * coordDeriv 1 D t - (2 * k + m + 2 : ℝ) * D t)
        (fun t => coordDeriv 0 C t + 1 / t 1 * coordDeriv 1 A t -
          (-1) ^ l * (2 * l - m : ℝ) * D t)
        (fun t => coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t) P)
      (radialAxialDomain m Ξ) :=
  smoothCKRightDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD

/-- **[PS12, (4)], p. 5**: `F` is right monogenic if
`∂ₓ₀A − r∂ᵣC = (2k + m)C + (−1)^{l+1}(2l − m)B`, `∂ₓ₀C + (1/r)∂ᵣA = (−1)ˡ(2l − m)D`,
`∂ₓ₀B − r∂ᵣD = (2k + m + 2)D`, `∂ₓ₀D + (1/r)∂ᵣB = 0`. -/
theorem equation_4 {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - t 1 * coordDeriv 1 C t =
      (2 * k + m : ℝ) * C t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * B t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 0 C t + 1 / t 1 * coordDeriv 1 A t =
      (-1) ^ l * (2 * l - m : ℝ) * D t)
    (e₃ : ∀ t ∈ Ξ, coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * k + m + 2 : ℝ) * D t)
    (e₄ : ∀ t ∈ Ξ, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0) :
    ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A B C D P) p = 0 :=
  smoothCKRightDirac_twoSidedAxialMul_eq_zero hΞ hpos hP hA hB hC hD ⟨e₁, e₂, e₃, e₄⟩

/-- **[PS12, p. 5]**: for a simultaneous solution of (3) and (4), `∂ₓ₀(B − C) = ∂ᵣ(B − C) = 0`. -/
theorem section_2_sub_deriv {k m l : ℕ} {Ξ : Set (Fin 2 → ℝ)} {A B C D : (Fin 2 → ℝ) → ℝ}
    (hL : TwoSidedVekuaLeftOn k m l A B C D Ξ) (hR : TwoSidedVekuaRightOn k m l A B C D Ξ)
    {t : Fin 2 → ℝ} (ht : t ∈ Ξ) (ht1 : t 1 ≠ 0) (hB : DifferentiableAt ℝ B t)
    (hC : DifferentiableAt ℝ C t) :
    coordDeriv 0 (fun s => B s - C s) t = 0 ∧ coordDeriv 1 (fun s => B s - C s) t = 0 :=
  coordDeriv_sub_eq_zero_of_twoSided hL hR ht ht1 hB hC

/-- **[PS12, p. 5]**: `B − C` is constant (on a connected `Ξ`). -/
theorem section_2_sub_const {k m l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hΞc : IsPreconnected Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1) {A B C D : (Fin 2 → ℝ) → ℝ}
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hL : TwoSidedVekuaLeftOn k m l A B C D Ξ)
    (hR : TwoSidedVekuaRightOn k m l A B C D Ξ) : ∃ c : ℝ, ∀ t ∈ Ξ, B t - C t = c :=
  exists_sub_eq_const_of_twoSided hΞ hΞc hpos hB hC hL hR

/-- **[PS12, p. 5]**: `B = C`, where `(2k + m) + (−1)ˡ(2l − m) ≠ 0` (for `k ≥ 1`,
`two_mul_add_add_neg_one_pow_mul_ne_zero`). -/
theorem section_2_eq {k m l : ℕ} {Ξ : Set (Fin 2 → ℝ)} {A B C D : (Fin 2 → ℝ) → ℝ}
    (hκ : (2 * k + m : ℝ) + (-1) ^ l * (2 * l - m : ℝ) ≠ 0)
    (hL : TwoSidedVekuaLeftOn k m l A B C D Ξ) (hR : TwoSidedVekuaRightOn k m l A B C D Ξ)
    {t : Fin 2 → ℝ} (ht : t ∈ Ξ) (ht1 : t 1 ≠ 0) (hB : DifferentiableAt ℝ B t)
    (hC : DifferentiableAt ℝ C t) : B t = C t :=
  eq_of_twoSided hκ hL hR ht ht1 hB hC

/-- **[PS12, p. 5], as printed: "we may conclude that `B = C`"** fails for `k = l = 0`, `m = 1`:
`A = x₀`, `B = 1`, `C = D = 0` solve (3) and (4) on the half plane. -/
theorem section_2_eq_printed :
    ¬ ∀ (k m l : ℕ) (Ξ : Set (Fin 2 → ℝ)) (A B C D : (Fin 2 → ℝ) → ℝ), IsOpen Ξ →
      (∀ t ∈ Ξ, 0 < t 1) → ContDiffOn ℝ 1 A Ξ → ContDiffOn ℝ 1 B Ξ → ContDiffOn ℝ 1 C Ξ →
      ContDiffOn ℝ 1 D Ξ → TwoSidedVekuaLeftOn k m l A B C D Ξ →
      TwoSidedVekuaRightOn k m l A B C D Ξ → ∀ t ∈ Ξ, B t = C t :=
  not_eq_of_twoSided_printed

/-- **[PS12, Proposition 1], p. 5**: if `A₁, A₂, A₃` are `C¹` in the open `Ξ ⊂ ℝ²₊` and satisfy
the overdetermined system (5), then `A₁ Pₖ,ₗ + A₂ x Pₖ,ₗ + A₂ Pₖ,ₗ x + A₃ x Pₖ,ₗ x` is two-sided
monogenic in `Ξ*`. -/
theorem proposition_1 {m k l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {A₁ A₂ A₃ : (Fin 2 → ℝ) → ℝ} (h₁ : ContDiffOn ℝ 1 A₁ Ξ)
    (h₂ : ContDiffOn ℝ 1 A₂ Ξ) (h₃ : ContDiffOn ℝ 1 A₃ Ξ)
    (e₁ : ∀ t ∈ Ξ, coordDeriv 0 A₁ t - t 1 * coordDeriv 1 A₂ t =
      ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * A₂ t)
    (e₂ : ∀ t ∈ Ξ, coordDeriv 0 A₂ t + 1 / t 1 * coordDeriv 1 A₁ t =
      (-1) ^ l * (2 * l - m : ℝ) * A₃ t)
    (e₃ : ∀ t ∈ Ξ, coordDeriv 0 A₂ t - t 1 * coordDeriv 1 A₃ t = (2 * k + m + 2 : ℝ) * A₃ t)
    (e₄ : ∀ t ∈ Ξ, coordDeriv 0 A₃ t + 1 / t 1 * coordDeriv 1 A₂ t = 0) :
    SmoothCKMonogenicOnNhd (twoSidedAxialMul m A₁ A₂ A₂ A₃ P) (radialAxialDomain m Ξ) ∧
      ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A₁ A₂ A₂ A₃ P) p = 0 :=
  isTwoSidedMonogenic_twoSidedAxialMul hΞ hpos hP h₁ h₂ h₃ ⟨e₁, e₂, e₃, e₄⟩

/-- **[PS12, (6)], p. 6**: for `Aⱼ(x₀, r) = exp(x₀) aⱼ(r)`, (5) gives (6). -/
theorem equation_6 {k m l : ℕ} {U : Set ℝ} (hU : IsOpen U) {a₁ a₂ a₃ : ℝ → ℝ}
    (h₁ : DifferentiableOn ℝ a₁ U) (h₂ : DifferentiableOn ℝ a₂ U) (h₃ : DifferentiableOn ℝ a₃ U)
    (h : TwoSidedVekuaOn k m l (fun t => Real.exp (t 0) * a₁ (t 1))
      (fun t => Real.exp (t 0) * a₂ (t 1)) (fun t => Real.exp (t 0) * a₃ (t 1)) {t | t 1 ∈ U}) :
    TwoSidedBesselSystemOn k m l a₁ a₂ a₃ U :=
  (twoSidedVekuaOn_exp_iff hU h₁ h₂ h₃).1 h

/-- **[PS12, p. 6]**: eliminating `a₃` from the last two equations of (6) yields
`r a₂″ + (2k + m + 1) a₂′ + r a₂ = 0`. -/
theorem section_2_bessel_equation {k m : ℕ} {U : Set ℝ} (hU : IsOpen U)
    (hUpos : ∀ r ∈ U, 0 < r) {a₂ a₃ : ℝ → ℝ} (h₂' : DifferentiableOn ℝ (deriv a₂) U)
    (e₃ : ∀ r ∈ U, a₂ r - r * deriv a₃ r = (2 * k + m + 2 : ℝ) * a₃ r)
    (e₄ : ∀ r ∈ U, a₃ r + deriv a₂ r / r = 0) :
    ∀ r ∈ U, r * deriv (deriv a₂) r + (2 * k + m + 1 : ℝ) * deriv a₂ r + r * a₂ r = 0 :=
  besselEquation_of_twoSidedBesselSystem hU hUpos h₂' e₃ e₄

/-- **[PS12, p. 6]**: `a₂(r) = r^{−k−m/2} Z_{k+m/2}(r)` solves `r a₂″ + (2k + m + 1) a₂′ + r a₂ = 0`
(`Z = C₁ J + C₂ Y` in the paper). -/
theorem section_2_a₂ {k m : ℕ} {Z : ℝ → ℝ → ℝ} (hZ : IsCylinderAt Z (k + m / 2))
    (hZ' : IsCylinderAt Z (k + m / 2 + 1)) {r : ℝ} (hr : 0 < r) :
    r * deriv (deriv (cylinderA₂ k m Z)) r + (2 * k + m + 1 : ℝ) * deriv (cylinderA₂ k m Z) r +
      r * cylinderA₂ k m Z r = 0 :=
  besselEquation_cylinderA₂ hZ hZ' hr

/-- **[PS12, p. 6]**: the general solution of `r a₂″ + (2k + m + 1) a₂′ + r a₂ = 0` on `r > 0` is
`a₂(r) = r^{−k−m/2}(C₁J_{k+m/2}(r) + C₂Y_{k+m/2}(r))`. -/
theorem section_2_general_solution {k m : ℕ} {a : ℝ → ℝ}
    (ha : DifferentiableOn ℝ a (Ioi 0)) (ha' : DifferentiableOn ℝ (deriv a) (Ioi 0))
    (hode : ∀ r ∈ Ioi (0 : ℝ),
      r * deriv (deriv a) r + (2 * k + m + 1 : ℝ) * deriv a r + r * a r = 0) :
    ∃ C₁ C₂ : ℝ, ∀ r ∈ Ioi (0 : ℝ), a r = r ^ (-(k + m / 2 : ℝ)) *
      (C₁ * besselJ (k + m / 2) r + C₂ * besselY (k + m / 2) r) :=
  exists_eq_cylinderA₂_besselJ_besselY ha ha' hode

/-- **[PS12, p. 6]**: hence `a₃ = −a₂′/r = r^{−k−m/2−1} Z_{k+m/2+1}`. -/
theorem section_2_a₃ {k m : ℕ} {Z : ℝ → ℝ → ℝ} (hZ : IsCylinderAt Z (k + m / 2)) {r : ℝ}
    (hr : 0 < r) : -(1 / r) * deriv (cylinderA₂ k m Z) r = cylinderA₃ k m Z r :=
  neg_one_div_mul_deriv_cylinderA₂ hZ hr

/-- **[PS12, p. 6]**: `a₁ = ((2k + m) + (−1)^{l+1}(2l − m)) a₂ − r² a₃` solves the first equation
of (6), and `a₁`, `a₂`, `a₃` fulfill the second; with the last two, they solve (6). -/
theorem section_2_system_6 {k m l : ℕ} {Z : ℝ → ℝ → ℝ} (hZ : IsCylinderAt Z (k + m / 2))
    (hZ' : IsCylinderAt Z (k + m / 2 + 1)) :
    TwoSidedBesselSystemOn k m l (cylinderA₁ k m l Z) (cylinderA₂ k m Z) (cylinderA₃ k m Z)
      (Ioi 0) :=
  twoSidedBesselSystemOn_cylinder hZ hZ'

/-- **[PS12, Proposition 2], p. 6**: with `a₁`, `a₂`, `a₃` as above, for every `Z` with the
recurrence relations at the orders `k + m/2`, `k + m/2 + 1`,
`exp(x₀)(a₁ Pₖ,ₗ + a₂ x Pₖ,ₗ + a₂ Pₖ,ₗ x + a₃ x Pₖ,ₗ x)` is two-sided monogenic in
`ℝ^{m+1} ∖ {x = 0}`. -/
theorem proposition_2 {m k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsHomogeneousTwoSided k l P) {Z : ℝ → ℝ → ℝ} (hZ : IsCylinderAt Z (k + m / 2))
    (hZ' : IsCylinderAt Z (k + m / 2 + 1)) :
    SmoothCKMonogenicOnNhd
        (twoSidedAxialMul m (fun t => Real.exp (t 0) * cylinderA₁ k m l Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m Z (t 1)) P)
        {p : ℝ × EuclideanPoint m | p.2 ≠ 0} ∧
      ∀ p ∈ {p : ℝ × EuclideanPoint m | p.2 ≠ 0}, smoothCKRightDirac
        (twoSidedAxialMul m (fun t => Real.exp (t 0) * cylinderA₁ k m l Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m Z (t 1)) P) p = 0 :=
  isTwoSidedMonogenic_exp_cylinder hP hZ hZ'

/-- **[PS12, Proposition 2], p. 6, for `C₂ = 0`**: with `a₂ = C₁ r^{−k−m/2} J_{k+m/2}`,
`a₃ = C₁ r^{−k−m/2−1} J_{k+m/2+1}` and `a₁` as above, the function is two-sided monogenic in
`ℝ^{m+1} ∖ {x = 0}`. -/
theorem proposition_2_besselJ {m k l : ℕ} (hm : 1 ≤ m)
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m} (hP : IsHomogeneousTwoSided k l P)
    (C₁ : ℝ) :
    SmoothCKMonogenicOnNhd
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) * cylinderA₁ k m l (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m (fun α s => C₁ * besselJ α s) (t 1)) P)
        {p : ℝ × EuclideanPoint m | p.2 ≠ 0} ∧
      ∀ p ∈ {p : ℝ × EuclideanPoint m | p.2 ≠ 0}, smoothCKRightDirac
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) * cylinderA₁ k m l (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m (fun α s => C₁ * besselJ α s) (t 1)) P) p =
        0 :=
  isTwoSidedMonogenic_exp_besselJ hm hP C₁

/-- **[PS12, Proposition 2], p. 6**: with `a₂ = r^{−k−m/2}(C₁J_{k+m/2} + C₂Y_{k+m/2})`,
`a₃ = r^{−k−m/2−1}(C₁J_{k+m/2+1} + C₂Y_{k+m/2+1})` and `a₁` as above, the function is two-sided
monogenic in `ℝ^{m+1} ∖ {x = 0}`. -/
theorem proposition_2_besselY {m k l : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m} (hP : IsHomogeneousTwoSided k l P)
    (C₁ C₂ : ℝ) :
    SmoothCKMonogenicOnNhd
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) *
            cylinderA₁ k m l (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₃ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1)) P)
        {p : ℝ × EuclideanPoint m | p.2 ≠ 0} ∧
      ∀ p ∈ {p : ℝ × EuclideanPoint m | p.2 ≠ 0}, smoothCKRightDirac
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) *
            cylinderA₁ k m l (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₃ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1)) P) p =
        0 :=
  isTwoSidedMonogenic_exp_besselJ_besselY hP C₁ C₂

/-- **[PS12, p. 7]**: substituting the power series into (5), the coefficients of `xⁿ₀/n!`
satisfy `A_{3,n+1} = −(1/r) A_{2,n}′`. -/
theorem section_2_recurrence_3 {k m l : ℕ} {U : Set ℝ} {A₁ A₂ A₃ : ℕ → ℝ → ℝ}
    (h : TwoSidedCoeffSystemOn k m l A₁ A₂ A₃ U) (n : ℕ) {r : ℝ} (hr : r ∈ U) :
    A₃ (n + 1) r = -(1 / r) * deriv (A₂ n) r :=
  h.recurrence₃ n hr

/-- **[PS12, p. 7]**: `A_{1,n+1} = r A_{2,n}′ + ((2k + m) + (−1)^{l+1}(2l − m)) A_{2,n}`. -/
theorem section_2_recurrence_1 {k m l : ℕ} {U : Set ℝ} {A₁ A₂ A₃ : ℕ → ℝ → ℝ}
    (h : TwoSidedCoeffSystemOn k m l A₁ A₂ A₃ U) (n : ℕ) {r : ℝ} (hr : r ∈ U) :
    A₁ (n + 1) r = r * deriv (A₂ n) r +
      ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) * A₂ n r :=
  h.recurrence₁ n hr

/-- **[PS12, p. 7]**: `A_{2,n+1} = −A_{2,n−1}″ − ((2k + m + 1)/r) A_{2,n−1}′`, `n ≥ 1`. -/
theorem section_2_recurrence_2 {k m l : ℕ} {U : Set ℝ} {A₁ A₂ A₃ : ℕ → ℝ → ℝ}
    (h : TwoSidedCoeffSystemOn k m l A₁ A₂ A₃ U) (hU : IsOpen U) (hUpos : ∀ r ∈ U, 0 < r)
    (hd : ∀ n, DifferentiableOn ℝ (deriv (A₂ n)) U) {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ∈ U) :
    A₂ (n + 1) r = -deriv (deriv (A₂ (n - 1))) r -
      (2 * k + m + 1 : ℝ) / r * deriv (A₂ (n - 1)) r :=
  h.recurrence₂ hU hUpos hd hn hr

/-- **[PS12, p. 7]**: for `Aⱼ(x₀, r) = ∑ₙ (xⁿ₀/n!) A_{j,n}(r)` smooth solving (5), the
coefficients `A_{j,n}(r) = ∂ⁿₓ₀Aⱼ(0, r)` (so `A_{j,0}(r) = Aⱼ(0, r)`, `A_{2,1}(r) = ∂ₓ₀A₂(0, r)`)
satisfy the system (5) written for the coefficients, whence the recurrence relations. -/
theorem section_2_power_series {k m l : ℕ} {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {A₁ A₂ A₃ : (Fin 2 → ℝ) → ℝ} (h₁ : ContDiffOn ℝ ∞ A₁ Ξ)
    (h₂ : ContDiffOn ℝ ∞ A₂ Ξ) (h₃ : ContDiffOn ℝ ∞ A₃ Ξ) (h : TwoSidedVekuaOn k m l A₁ A₂ A₃ Ξ) :
    TwoSidedCoeffSystemOn k m l (fun n r => (coordDeriv 0)^[n] A₁ ![0, r])
      (fun n r => (coordDeriv 0)^[n] A₂ ![0, r]) (fun n r => (coordDeriv 0)^[n] A₃ ![0, r])
      {r | (![0, r] : Fin 2 → ℝ) ∈ Ξ} :=
  twoSidedCoeffSystemOn_iteratedDeriv hΞ hpos h₁ h₂ h₃ h

/-- **[PS12, p. 7]**: clearly, `A_{2,2n} = ∑_{j=1}^{2n} c_{n,j} A_{2,0}^{(2n−j+1)}/r^{j−1}` and
`A_{2,2n+1} = ∑_{j=1}^{2n} c_{n,j} A_{2,1}^{(2n−j+1)}/r^{j−1}`, `n ∈ ℕ`, `c_{n,j} ∈ ℤ`. -/
theorem section_2_closed_form (k m : ℕ) : ∃ c : ℕ → ℕ → ℤ, ∀ (U : Set ℝ), IsOpen U →
    (∀ r ∈ U, 0 < r) → ∀ A₂ : ℕ → ℝ → ℝ, ContDiffOn ℝ ∞ (A₂ 0) U → ContDiffOn ℝ ∞ (A₂ 1) U →
    (∀ n, 1 ≤ n → ∀ r ∈ U, A₂ (n + 1) r = -deriv (deriv (A₂ (n - 1))) r -
      (2 * k + m + 1 : ℝ) / r * deriv (A₂ (n - 1)) r) →
    ∀ n, 1 ≤ n → ∀ r ∈ U,
      A₂ (2 * n) r = ∑ j ∈ Finset.Icc 1 (2 * n),
        (c n j : ℝ) * iteratedDeriv (2 * n - j + 1) (A₂ 0) r / r ^ (j - 1) ∧
      A₂ (2 * n + 1) r = ∑ j ∈ Finset.Icc 1 (2 * n),
        (c n j : ℝ) * iteratedDeriv (2 * n - j + 1) (A₂ 1) r / r ^ (j - 1) :=
  exists_vekuaSeriesCoeff k m

end CliffordAnalysis.PS12
