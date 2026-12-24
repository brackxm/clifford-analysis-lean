/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialDerivative
public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialRealization
public import CliffordAnalysis.GeneralizedPower.TwoSidedCKExtension
public import CliffordAnalysis.GeneralizedPower.TwoSidedPlaneWaveSpan
public import CliffordAnalysis.Smooth.TwoSidedGrade
public import CliffordAnalysis.Spherical.FunkHeckeIntegrable

/-!
# [PSS17b]: On two-sided monogenic functions of axial type

D. Peña Peña, I. Sabadini and F. Sommen, "On two-sided monogenic functions of axial type,"
*Moscow Mathematical Journal* 17(1), 129–143, 2017, doi:10.17323/1609-4514-2017-17-1-129-143 (read
in the preprint arXiv:1609.07794v1, 17 pages; page numbers below are the preprint's).

The paper's numbered results and claim-making displays, stated as the paper states them, each
proved by one declaration of the library. The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`);
`ℝ^{m+1} = ℝ × ℝᵐ` with `∂ₓ₀ + ∂ₓ` from the left (`smoothCKDirac`) and the right
(`smoothCKRightDirac`), `∂ₓ` (`smoothDirac`, `smoothRightDirac`); on polynomials
`CliffordPolynomial m`, `CKPolynomial m`, `ckDirac`, `ckRightDirac`, `ckExtension` (`CK`), `x·`, `·x`, `|x|²·`
(`polynomialPosition`, `polynomialRightPosition`, `polynomialRadiusSq`), `M_l(n) ∩ M_r(n)`
(`homogeneousTwoSidedMonogenicSubmodule`), `[·]ₗ` (`gradeProj`, `polyGradeProj`);
`μₗ = (−1)ˡ(2l − m)` (`twoSidedMu`); `Pₖ,ₗ` a homogeneous monogenic `l`-vector
(`IsHomogeneousTwoSided`, or a polynomial `P ∈ homogeneousMonogenicSubmodule m k` with `l`-vector
values); `F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` is `twoSidedAxialMul m A B C D P` on
`radialAxialDomain m Ξ`, and `(M + (x/r)N)Pₖ,ₗ` is `radialAxialMul m M N P`; (15) is
`twoSidedFischerSum`, the right side of Theorem 3 `twoSidedAxialSum`, the polynomials (17)
`twoSidedAxialEven`, `twoSidedAxialOdd`, and their CK extensions `twoSidedAxialCK m`; the real and
imaginary parts of `I_h` are `twoSidedPlaneWaveRe`, `twoSidedPlaneWaveIm`, with `A_h`, `B_h`, `D_h`
(`twoSidedPlaneWaveA`, `…B`, `…D`); `F(∂ₓ₀ − ∂ₓ)` is `smoothCKRightConjugateDirac`.

Where the formal statements depart from the paper:

* `ℂ ⊗ ℝ_{0,m}` (§3) is read through real and imaginary parts, `Im I_h = Re I_{−ih}`; `h` is
  holomorphic on an open `Ξ ⊆ ℂ` with `x₀ + isy ∈ Ξ` for `x₀ + iy ∈ Ξ`, `|s| ≤ 1`, and `I_h`
  lives on `{(x₀, x) : x₀ + i|x| ∈ Ξ}`; the Gegenbauer forms need `m ≥ 3` (`C_k^0(1) = 0`), as in [PS15], and
  the closed forms hold off `x = 0`;
* the "only if" of Proposition 1 assumes `Pₖ,ₗ ≠ 0` (Definition 2's `1 ≤ l ≤ m − 1` is used; for
  `l ∈ {0, m}` the proposition fails, [PS12]'s erratum);
* §2 assumes `m ≥ 1` (Lemma 1 fails for `m = 0`); Theorem 2's second decomposition `k ≥ 1`; the
  first family of Corollary 1 at `n = 0` is `Pₖ,ₗ` itself (the printed `αₙ,ₗ` divides by `2n`), and
  Example 2 at `n = 0` is stated with the limit constant;
* Theorem 1 is stated as existence and uniqueness on an `x₀`-normal neighbourhood (`m ≥ 1`) and the
  series near `x₀ = 0`, in coordinates; Remark 2 for analytic `g` as multiple power series, and for
  polynomials;
* the two-sidedness of (19) assumes `M`, `N` of class `C²` (so that the coefficients (19) are `C¹`);
  Theorem 6 takes the neighbourhood of `Ω` to be `Ξ*` for an open `Ξ` of the half plane containing
  the rectangle, and gives the conclusion on an open box `U* ⊇ Ω`;
* the moment display of p. 13 is proved for natural `ρ`, the values used.

Errata (`…_printed`): the display `Γ(n/2) = √π(n − 2)!!/2^{(n−1)/2}` of p. 13 holds for odd `n`
only, so the constant `√(2π)(m − 3)!!` of Example 1 holds for odd `m` (it is
`√π 2^{(m−2)/2}Γ((m − 1)/2)` in general); both constants of Example 2 are wrong for every `m`;
Remark 3 fails in even dimension for the constant pseudoscalar.

This file is [PSS17b]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Set Complex MeasureTheory Filter
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.PSS17b


/-! ## §1 -/

/-- **[PSS17b, (1)], p. 2**: conjugation reverses products, `(ab)‾ = b̄ ā`. -/
theorem equation_1 :
    ∀ {n : ℕ} (a b : EuclideanCliffordAlgebra n),
      (cliffordConj : EuclideanCliffordAlgebra n → EuclideanCliffordAlgebra n) (a * b) =
        (cliffordConj : EuclideanCliffordAlgebra n → EuclideanCliffordAlgebra n) b *
          (cliffordConj : EuclideanCliffordAlgebra n → EuclideanCliffordAlgebra n) a :=
  @cliffordConj_mul

/-- **[PSS17b, p. 3]**: `Δ = (∂ₓ₀ + ∂ₓ)(∂ₓ₀ − ∂ₓ)`, on CK polynomials. -/
theorem section_1_laplace :
    ∀ {n : ℕ} (f : CKPolynomial n), ckDirac (ckConjugateDirac f) = ckLaplacian f :=
  @ckDirac_ckConjugateDirac

/-- **[PSS17b, Theorem 1], p. 3 (Cauchy–Kowalevski extension theorem)**: a function analytic in
an open `Ω ⊆ ℝᵐ` has a left monogenic extension to an open (`x₀`-normal) neighbourhood of `Ω`. -/
theorem theorem_1 :
    ∀ {n : ℕ},
      n ≠ 0 →
        ∀ {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)},
          IsOpen Ω →
            (∀ y ∈ Ω, HasMultiPowerSeriesAt f y) →
              ∃ (U : Set (ℝ × EuclideanPoint n)),
                IsX0NormalNhd Ω U ∧
                  ∃ (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n),
                    SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  @exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq

/-- **[PSS17b, Theorem 1], p. 3**: the extension is unique (on an `x₀`-normal neighbourhood). -/
theorem theorem_1_unique :
    ∀ {n : ℕ},
      1 ≤ n →
        ∀ {Ω : Set (EuclideanPoint n)} {U : Set (ℝ × EuclideanPoint n)},
          IsX0NormalNhd Ω U →
            ∀ {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n},
              SmoothCKMonogenicOnNhd F₁ U → SmoothCKMonogenicOnNhd F₂ U → (∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) → EqOn F₁ F₂ U :=
  @IsX0NormalNhd.eqOn_of_smoothCKMonogenicOnNhd

/-- **[PSS17b, Theorem 1], p. 3**: the extension is `CK[g](x₀, x) = ∑ₙ ((−x₀)ⁿ/n!) ∂ₓⁿ g(x)` near
`x₀ = 0`. -/
theorem theorem_1_series :
    ∀ {m : ℕ},
      1 ≤ m →
        ∀ {U : Set (ℝ × EuclideanPoint m)},
          IsOpen U →
            ∀ {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m},
              SmoothCKMonogenicOnNhd F U →
                ∀ {Ω : Set (EuclideanPoint m)},
                  IsOpen Ω →
                    (∀ x ∈ Ω, (0, x) ∈ U) →
                      ∀ {g : EuclideanPoint m → EuclideanCliffordAlgebra m},
                        (∀ x ∈ Ω, F (0, x) = g x) →
                          ∀ {x : EuclideanPoint m},
                            x ∈ Ω →
                              ∀ᶠ (x₀ : ℝ) in nhds 0,
                                HasSum
                                  (fun (n : ℕ) ↦
                                    (euclideanCliffordCoordinateEquiv m :
                                        EuclideanCliffordAlgebra m → EuclideanCliffordCoordinates m)
                                      (((-x₀) ^ n / (↑(Nat.factorial n) : ℝ)) • smoothDirac^[n] g x))
                                  ((euclideanCliffordCoordinateEquiv m :
                                      EuclideanCliffordAlgebra m → EuclideanCliffordCoordinates m)
                                    (F (x₀, x))) :=
  @eventually_hasSum_ckSeries

/-- **[PSS17b, (3)–(4)], p. 3**: for an axial left monogenic `(M + (x/r)N) Pₖ`, `M` and `N` satisfy
the Vekua-type system (4). -/
theorem equation_4 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k : ℕ},
      1 ≤ m →
        IsOpen Ξ →
          (∀ t ∈ Ξ, 0 < t 1) →
            ∀ {Q : EuclideanPoint m → EuclideanCliffordAlgebra m},
              SmoothMonogenic Q →
                (∀ (s : ℝ) (x : EuclideanPoint m), Q (s • x) = s ^ k • Q x) →
                  Q ≠ 0 →
                    ∀ {A B : (Fin 2 → ℝ) → ℝ},
                      ContDiffOn ℝ 1 A Ξ →
                        ContDiffOn ℝ 1 B Ξ →
                          (∀ p ∈ radialAxialDomain m Ξ, smoothCKDirac (radialAxialMul m A B Q) p = 0) →
                            ∀ t ∈ Ξ,
                              coordDeriv 0 A t - coordDeriv 1 B t = (2 * (↑k : ℝ) + (↑m : ℝ) - 1) / t 1 * B t ∧
                                coordDeriv 0 B t + coordDeriv 1 A t = 0 :=
  @vekua_of_smoothCKDirac_radialAxialMul_eq_zero

/-- **[PSS17b, (5)], p. 3**: every homogeneous left monogenic polynomial of degree `k` in `ℝ^{m+1}`
is a sum of `CK[xⁿ P_{k−n}]`, `P_{k−n} ∈ M_l(k − n)`. -/
theorem equation_5 :
    ∀ {n : ℕ},
      0 < n → ∀ (d : ℕ), ⨆ (s : Fin (d + 1)), ckPositionMonogenicPiece n d s = homogeneousCKMonogenicSubmodule n d :=
  @iSup_ckPositionMonogenicPiece

/-- **[PSS17b, p. 4]**: for an `l`-vector valued function `∂ₓF = 0` iff `F∂ₓ = 0`, so `Pₖ,ₗ` is
two-sided monogenic. -/
theorem section_1_two_sided :
    ∀ {m : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
      {r : ℕ},
      (∀ (y : EuclideanPoint m), F y ∈ euclideanGrade m r) →
        ∀ (x : EuclideanPoint m),
          (smoothDirac F x = 0 ↔ smoothRightDirac F x = 0) ∧
            (smoothDirac F x = 0 ↔ smoothDiracInner F x = 0 ∧ smoothDiracOuter F x = 0) :=
  @smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero

/-- **[PSS17b, p. 4]**: a homogeneous left monogenic `l`-vector valued `Pₖ,ₗ` is homogeneous
two-sided monogenic. -/
theorem section_1_two_sided_polynomial :
    ∀ {m k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      SmoothMonogenic P →
        (∀ (t : ℝ) (x : EuclideanPoint m), P (t • x) = t ^ k • P x) →
          (∀ (x : EuclideanPoint m), P x ∈ euclideanGrade m l) → IsHomogeneousTwoSided k l P :=
  @IsHomogeneousTwoSided.of_smoothMonogenic

/-- **[PSS17b, Proposition 1], p. 4**: for `1 ≤ l ≤ m − 1` and `Pₖ,ₗ ≠ 0`, `F = A Pₖ,ₗ + B x Pₖ,ₗ +
C Pₖ,ₗ x + D x Pₖ,ₗ x` is two-sided monogenic iff `C = B` and (7) (`TwoSidedVekuaOn`). -/
theorem proposition_1 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            P ≠ 0 →
              1 ≤ l →
                l < m →
                  ∀ {A B C D : (Fin 2 → ℝ) → ℝ},
                    ContDiffOn ℝ 1 A Ξ →
                      ContDiffOn ℝ 1 B Ξ →
                        ContDiffOn ℝ 1 C Ξ →
                          ContDiffOn ℝ 1 D Ξ →
                            ((SmoothCKMonogenicOnNhd (twoSidedAxialMul m A B C D P) (radialAxialDomain m Ξ) ∧
                                ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A B C D P) p = 0) ↔
                              (∀ t ∈ Ξ, C t = B t) ∧ TwoSidedVekuaOn k m l A B D Ξ) :=
  @isTwoSidedMonogenic_twoSidedAxialMul_iff

/-- **[PSS17b, (7)], p. 4**: the system of Proposition 1 with `μₗ = (−1)ˡ(2l − m)`. -/
theorem equation_7 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ} {A B D : (Fin 2 → ℝ) → ℝ},
      TwoSidedVekuaOn k m l A B D Ξ ↔
        ∀ t ∈ Ξ,
          coordDeriv 0 A t - t 1 * coordDeriv 1 B t = (2 * (↑k : ℝ) + (↑m : ℝ) - twoSidedMu m l) * B t ∧
            coordDeriv 0 B t + 1 / t 1 * coordDeriv 1 A t = twoSidedMu m l * D t ∧
              coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * (↑k : ℝ) + (↑m : ℝ) + 2) * D t ∧
                coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0 :=
  @twoSidedVekuaOn_iff_twoSidedMu

/-! ## §2 -/

/-- **[PSS17b, (8)], p. 5**: `∑ⱼ eⱼ a eⱼ = μₗ a` for an `l`-vector `a`. -/
theorem equation_8 :
    ∀ {m l : ℕ} {a : EuclideanCliffordAlgebra m},
      a ∈ euclideanGrade m l →
        ∑ j : Fin m,
            (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                  (standardBasisVector j) *
                a *
              (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                (standardBasisVector j) =
          twoSidedMu m l • a :=
  @sum_gen_mul_mul_gen_eq_twoSidedMu

/-- **[PSS17b, Proposition 2], p. 5**, pointwise: `F` is two-sided monogenic iff each `[F]ₗ` is left
monogenic. -/
theorem proposition_2 :
    ∀ {m : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
      {x : EuclideanPoint m},
      DifferentiableAt ℝ (cliffordCoordinates F) x →
        (smoothDirac F x = 0 ∧ smoothRightDirac F x = 0 ↔
          ∀ (l : ℕ),
            smoothDirac
                (fun (y : EuclideanPoint m) ↦
                  (gradeProj m l : EuclideanCliffordAlgebra m → EuclideanCliffordAlgebra m) (F y))
                x =
              0) :=
  @smoothDirac_eq_zero_and_smoothRightDirac_eq_zero_iff

/-- **[PSS17b, Proposition 2], p. 5**: `F` is two-sided monogenic in `Ω` iff each `[F]ₗ` is left
monogenic in `Ω`. -/
theorem proposition_2_open :
    ∀ {m : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
      {Ω : Set (EuclideanPoint m)},
      (∀ x ∈ Ω, CliffordSmoothAt F x) →
        (SmoothTwoSidedMonogenicOnNhd F Ω ↔
          ∀ (l : ℕ),
            SmoothMonogenicOnNhd
              (fun (y : EuclideanPoint m) ↦ (gradeProj m l : EuclideanCliffordAlgebra m → EuclideanCliffordAlgebra m) (F y))
              Ω) :=
  @smoothTwoSidedMonogenicOnNhd_iff_gradeProj

/-- **[PSS17b, Remark 1], p. 5**: the scalar part of a two-sided monogenic function on a
connected open set is constant. -/
theorem remark_1_scalar :
    ∀ {m : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
      {Ω : Set (EuclideanPoint m)},
      IsOpen Ω →
        IsPreconnected Ω →
          SmoothTwoSidedMonogenicOnNhd F Ω →
            ∃ (c : EuclideanCliffordAlgebra m),
              ∀ x ∈ Ω, (gradeProj m 0 : EuclideanCliffordAlgebra m → EuclideanCliffordAlgebra m) (F x) = c :=
  @exists_eqOn_const_gradeProj_zero

/-- **[PSS17b, Remark 1], p. 5**: the pseudoscalar part of a two-sided monogenic function on a
connected open set is constant. -/
theorem remark_1_pseudoscalar :
    ∀ {m : ℕ} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
      {Ω : Set (EuclideanPoint m)},
      IsOpen Ω →
        IsPreconnected Ω →
          SmoothTwoSidedMonogenicOnNhd F Ω →
            ∃ (c : EuclideanCliffordAlgebra m),
              ∀ x ∈ Ω, (gradeProj m m : EuclideanCliffordAlgebra m → EuclideanCliffordAlgebra m) (F x) = c :=
  @exists_eqOn_const_gradeProj_top

/-- **[PSS17b, p. 6]**: `∂ₓA = (∂ᵣA/r) x`. -/
theorem section_2_dirac_radial :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          ∀ {A : (Fin 2 → ℝ) → ℝ},
            ContDiffOn ℝ 1 A Ξ →
              ∀ {p : ℝ × EuclideanPoint m},
                p ∈ radialAxialDomain m Ξ →
                  smoothCKSpatialDirac
                      (fun (q : ℝ × EuclideanPoint m) ↦
                        A (radialPlanePoint (Prod.fst q) √(euclideanNormSq (Prod.snd q))) • 1)
                      p =
                    (1 / √(euclideanNormSq (Prod.snd p)) *
                        coordDeriv 1 A (radialPlanePoint (Prod.fst p) √(euclideanNormSq (Prod.snd p)))) •
                      (CliffordAlgebra.ι (euclideanQuadraticForm m) :
                          (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                        (Prod.snd p) :=
  @smoothCKSpatialDirac_radial

/-- **[PSS17b, (11)], p. 6**: `∂ₓ(A Pₖ,ₗ) = (∂ᵣA/r) x Pₖ,ₗ`. -/
theorem equation_11 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {A : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 A Ξ →
                EqOn (smoothCKSpatialDirac (twoSidedAxialMul m A 0 0 0 P))
                  (twoSidedAxialMul m 0 (fun (t : Fin 2 → ℝ) ↦ 1 / t 1 * coordDeriv 1 A t) 0 0 P) (radialAxialDomain m Ξ) :=
  @smoothCKSpatialDirac_twoSidedAxialMul_A

/-- **[PSS17b, p. 6]**: `∂ₓ(x f) = −m f − 2 ∑ⱼ xⱼ ∂ₓⱼ f − x ∂ₓ f`. -/
theorem section_2_dirac_x_mul :
    ∀ {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m},
      DifferentiableAt ℝ (cliffordCoordinates f) x →
        smoothDirac
            (fun (y : EuclideanPoint m) ↦
              (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m)) y *
                f y)
            x =
          -(↑m : ℝ) • f x - 2 • smoothEuler f x -
            (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m)) x *
              smoothDirac f x :=
  @smoothDirac_ι_mul_eq

/-- **[PSS17b, (12)], p. 6**: `∂ₓ(B x Pₖ,ₗ) = −((2k + m)B + r∂ᵣB) Pₖ,ₗ`. -/
theorem equation_12 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {B : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 B Ξ →
                EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 B 0 0 P))
                  (twoSidedAxialMul m (fun (t : Fin 2 → ℝ) ↦ -((2 * (↑k : ℝ) + (↑m : ℝ)) * B t + t 1 * coordDeriv 1 B t)) 0
                    0 0 P)
                  (radialAxialDomain m Ξ) :=
  @smoothCKSpatialDirac_twoSidedAxialMul_B

/-- **[PSS17b, p. 6]**: `∂ₓ(Pₖ,ₗ x) = μₗ Pₖ,ₗ`. -/
theorem section_2_dirac_P_x :
    ∀ {m k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsHomogeneousTwoSided k l P →
        ∀ (x : EuclideanPoint m),
          smoothDirac
              (fun (y : EuclideanPoint m) ↦
                P y *
                  (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                    y)
              x =
            ((-1) ^ l * (2 * (↑l : ℝ) - (↑m : ℝ))) • P x :=
  @IsHomogeneousTwoSided.smoothDirac_mul_ι

/-- **[PSS17b, (13)], p. 6**: `∂ₓ(C Pₖ,ₗ x) = μₗ C Pₖ,ₗ + (∂ᵣC/r) x Pₖ,ₗ x`. -/
theorem equation_13 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {C : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 C Ξ →
                EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 0 C 0 P))
                  (twoSidedAxialMul m (fun (t : Fin 2 → ℝ) ↦ (-1) ^ l * (2 * (↑l : ℝ) - (↑m : ℝ)) * C t) 0 0
                    (fun (t : Fin 2 → ℝ) ↦ 1 / t 1 * coordDeriv 1 C t) P)
                  (radialAxialDomain m Ξ) :=
  @smoothCKSpatialDirac_twoSidedAxialMul_C

/-- **[PSS17b, (14)], p. 6**: `∂ₓ(D x Pₖ,ₗ x) = −μₗ D x Pₖ,ₗ − ((2k + m + 2)D + r∂ᵣD) Pₖ,ₗ x`. -/
theorem equation_14 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {D : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 D Ξ →
                EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 0 0 D P))
                  (twoSidedAxialMul m 0 (fun (t : Fin 2 → ℝ) ↦ (-1) ^ (l + 1) * (2 * (↑l : ℝ) - (↑m : ℝ)) * D t)
                    (fun (t : Fin 2 → ℝ) ↦ -((2 * (↑k : ℝ) + (↑m : ℝ) + 2) * D t + t 1 * coordDeriv 1 D t)) 0 P)
                  (radialAxialDomain m Ξ) :=
  @smoothCKSpatialDirac_twoSidedAxialMul_D

/-- **[PSS17b, p. 6]**, "in the same way": `(A Pₖ,ₗ)∂ₓ`. -/
theorem equation_11_right :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {A : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 A Ξ →
                ∀ {p : ℝ × EuclideanPoint m},
                  p ∈ radialAxialDomain m Ξ →
                    smoothRightDirac (fun (x : EuclideanPoint m) ↦ twoSidedAxialMul m A 0 0 0 P (Prod.fst p, x))
                        (Prod.snd p) =
                      twoSidedAxialMul m 0 0 (fun (t : Fin 2 → ℝ) ↦ 1 / t 1 * coordDeriv 1 A t) 0 P p :=
  @smoothRightDirac_twoSidedAxialMul_A

/-- **[PSS17b, p. 6]**: `(B x Pₖ,ₗ)∂ₓ`. -/
theorem equation_12_right :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {B : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 B Ξ →
                ∀ {p : ℝ × EuclideanPoint m},
                  p ∈ radialAxialDomain m Ξ →
                    smoothRightDirac (fun (x : EuclideanPoint m) ↦ twoSidedAxialMul m 0 B 0 0 P (Prod.fst p, x))
                        (Prod.snd p) =
                      twoSidedAxialMul m (fun (t : Fin 2 → ℝ) ↦ (-1) ^ l * (2 * (↑l : ℝ) - (↑m : ℝ)) * B t) 0 0
                        (fun (t : Fin 2 → ℝ) ↦ 1 / t 1 * coordDeriv 1 B t) P p :=
  @smoothRightDirac_twoSidedAxialMul_B

/-- **[PSS17b, p. 6]**: `(C Pₖ,ₗ x)∂ₓ`. -/
theorem equation_13_right :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {C : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 C Ξ →
                ∀ {p : ℝ × EuclideanPoint m},
                  p ∈ radialAxialDomain m Ξ →
                    smoothRightDirac (fun (x : EuclideanPoint m) ↦ twoSidedAxialMul m 0 0 C 0 P (Prod.fst p, x))
                        (Prod.snd p) =
                      twoSidedAxialMul m (fun (t : Fin 2 → ℝ) ↦ -((2 * (↑k : ℝ) + (↑m : ℝ)) * C t + t 1 * coordDeriv 1 C t))
                        0 0 0 P p :=
  @smoothRightDirac_twoSidedAxialMul_C

/-- **[PSS17b, p. 6]**: `(D x Pₖ,ₗ x)∂ₓ`. -/
theorem equation_14_right :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {D : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 D Ξ →
                ∀ {p : ℝ × EuclideanPoint m},
                  p ∈ radialAxialDomain m Ξ →
                    smoothRightDirac (fun (x : EuclideanPoint m) ↦ twoSidedAxialMul m 0 0 0 D P (Prod.fst p, x))
                        (Prod.snd p) =
                      twoSidedAxialMul m 0
                        (fun (t : Fin 2 → ℝ) ↦ -((2 * (↑k : ℝ) + (↑m : ℝ) + 2) * D t + t 1 * coordDeriv 1 D t))
                        (fun (t : Fin 2 → ℝ) ↦ (-1) ^ (l + 1) * (2 * (↑l : ℝ) - (↑m : ℝ)) * D t) 0 P p :=
  @smoothRightDirac_twoSidedAxialMul_D

/-- **[PSS17b, Lemma 1], p. 7**: if `Rₙ, Sₙ ∈ M_l(n) ∩ M_r(n)`, `S_k = 0` and (15) vanishes, then
`Rₙ = Sₙ = 0` for `n ≥ 1`, `[R₀]ₗ = [S₀]ₗ = 0` for `1 ≤ l ≤ m − 1`, `[R₀]₀ = (−1)ᵏ[S₀]₀`, `[R₀]_m =
(−1)^{m+k−1}[S₀]_m` (`m ≥ 1`). -/
theorem lemma_1 :
    ∀ {m k : ℕ} {R S : ℕ → CliffordPolynomial m},
      0 < m →
        (∀ n ≤ k, R n ∈ homogeneousTwoSidedMonogenicSubmodule m n) →
          (∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) →
            S k = 0 →
              twoSidedFischerSum m k R S = 0 →
                (∀ (n : ℕ), 1 ≤ n → n ≤ k → R n = 0 ∧ S n = 0) ∧
                  (∀ (l : ℕ),
                      1 ≤ l →
                        l ≤ m - 1 →
                          (polyGradeProj m l : CliffordPolynomial m → CliffordPolynomial m) (R 0) = 0 ∧
                            (polyGradeProj m l : CliffordPolynomial m → CliffordPolynomial m) (S 0) = 0) ∧
                    (polyGradeProj m 0 : CliffordPolynomial m → CliffordPolynomial m) (R 0) =
                        (-1 : ℝ) ^ k • (polyGradeProj m 0 : CliffordPolynomial m → CliffordPolynomial m) (S 0) ∧
                      (polyGradeProj m m : CliffordPolynomial m → CliffordPolynomial m) (R 0) =
                        (-1 : ℝ) ^ (m + k - 1) • (polyGradeProj m m : CliffordPolynomial m → CliffordPolynomial m) (S 0) :=
  @eq_zero_of_twoSidedFischerSum_eq_zero

/-- **[PSS17b, Theorem 2], p. 8**, the first decomposition: `Pₖ = Hₖ + |x|² P_{k−2}`. -/
theorem theorem_2_harmonic :
    ∀ {n d : ℕ},
      0 < n →
        Submodule.restrictScalars ℝ (homogeneousCliffordSubmodule n (d + 2)) =
          homogeneousHarmonicSubmodule n (d + 2) ⊔ homogeneousRadiusSqSubmodule n d :=
  @homogeneousCliffordSubmodule_eq_sup_harmonic_radiusSq

/-- **[PSS17b, Theorem 2], p. 8**, the second decomposition: `Pₖ = Mₖ + x P_{k−1} + Q_{k−1} x`, `Mₖ
∈ M_l(k) ∩ M_r(k)` (`m ≥ 1`, `k ≥ 1`). -/
theorem theorem_2 :
    ∀ {m : ℕ},
      0 < m →
        ∀ {k : ℕ},
          1 ≤ k →
            ∀ {P : CliffordPolynomial m},
              P ∈ homogeneousCliffordSubmodule m k →
                ∃ M ∈ homogeneousTwoSidedMonogenicSubmodule m k,
                  ∃ P₁ ∈ homogeneousCliffordSubmodule m (k - 1),
                    ∃ Q₁ ∈ homogeneousCliffordSubmodule m (k - 1),
                      P = M + polynomialPosition P₁ + polynomialRightPosition Q₁ :=
  @exists_twoSided_add_position_add_rightPosition

/-- **[PSS17b, Remark 2], p. 8**, for polynomials: `CK[g]` is two-sided monogenic iff `∂ₓg = g∂ₓ`.
-/
theorem remark_2_polynomial :
    ∀ {m : ℕ} (g : CliffordPolynomial m),
      ckRightDirac (ckExtension g) = 0 ↔ polynomialDirac g = polynomialRightDirac g :=
  @ckRightDirac_ckExtension_eq_zero_iff

/-- **[PSS17b, Remark 2], p. 8**: the left monogenic extension of `g` on an `x₀`-normal
neighbourhood is right monogenic iff `∂ₓg = g∂ₓ`. -/
theorem remark_2_extension :
    ∀ {m : ℕ},
      1 ≤ m →
        ∀ {Ω : Set (EuclideanPoint m)},
          IsOpen Ω →
            ∀ {U : Set (ℝ × EuclideanPoint m)},
              IsX0NormalNhd Ω U →
                ∀ {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m},
                  SmoothCKMonogenicOnNhd F U →
                    ∀ {g : EuclideanPoint m → EuclideanCliffordAlgebra m},
                      (∀ x ∈ Ω, F (0, x) = g x) →
                        ((∀ p ∈ U, smoothCKRightDirac F p = 0) ↔ ∀ x ∈ Ω, smoothDirac g x = smoothRightDirac g x) :=
  @IsX0NormalNhd.smoothCKRightDirac_eq_zero_iff

/-- **[PSS17b, Remark 2], p. 8**: an analytic `g` has a two-sided monogenic extension iff `∂ₓg =
g∂ₓ`. -/
theorem remark_2 :
    ∀ {m : ℕ},
      1 ≤ m →
        ∀ {Ω : Set (EuclideanPoint m)},
          IsOpen Ω →
            ∀ {g : EuclideanPoint m → EuclideanCliffordAlgebra m},
              (∀ y ∈ Ω, HasMultiPowerSeriesAt g y) →
                ((∃ (U : Set (ℝ × EuclideanPoint m)),
                    IsOpen U ∧
                      (∀ x ∈ Ω, (0, x) ∈ U) ∧
                        ∃ (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m),
                          SmoothCKMonogenicOnNhd F U ∧ (∀ p ∈ U, smoothCKRightDirac F p = 0) ∧ ∀ x ∈ Ω, F (0, x) = g x) ↔
                  ∀ x ∈ Ω, smoothDirac g x = smoothRightDirac g x) :=
  @exists_twoSided_extension_iff

/-- **[PSS17b, proof of Theorem 3], p. 9**: a homogeneous `g` with `∂ₓg = g∂ₓ` is `twoSidedAxialSum
m k S` for two-sided monogenic `Sₙ`. -/
theorem theorem_3_boundary :
    ∀ {m : ℕ},
      0 < m →
        ∀ {k : ℕ} {g : CliffordPolynomial m},
          g ∈ homogeneousCliffordSubmodule m k →
            polynomialDirac g = polynomialRightDirac g →
              ∃ (S : ℕ → CliffordPolynomial m),
                (∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) ∧ g = twoSidedAxialSum m k S :=
  @exists_eq_twoSidedAxialSum

/-- **[PSS17b, Theorem 3], p. 8**: a homogeneous two-sided monogenic polynomial of degree `k` in
`ℝ^{m+1}` is `CK` of `S_k + ∑_{n odd} |x|^{n−1}(x S_{k−n} + S_{k−n} x) + ∑_{n even} ∑ₗ
(λₙ,ₗ|x|ⁿ[S_{k−n}]ₗ + |x|^{n−2}x[S_{k−n}]ₗx)`, `λₙ,ₗ = −(2k + m − n − μₗ)/n`. -/
theorem theorem_3 :
    ∀ {m : ℕ},
      0 < m →
        ∀ {k : ℕ} {M : CKPolynomial m},
          M ∈ homogeneousCKSubmodule m k →
            ckDirac M = 0 →
              ckRightDirac M = 0 →
                ∃ (S : ℕ → CliffordPolynomial m),
                  (∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) ∧ M = ckExtension (twoSidedAxialSum m k S) :=
  @exists_eq_ckExtension_twoSidedAxialSum

/-- **[PSS17b, Corollary 1], p. 10**: every two-sided monogenic homogeneous polynomial in `ℝ^{m+1}`
is a finite sum of the polynomials (17) (with `Pₖ,ₗ` itself for `n = 0` of the first family). -/
theorem corollary_1 :
    ∀ {m : ℕ},
      0 < m →
        ∀ {k : ℕ} {M : CKPolynomial m},
          M ∈ homogeneousCKSubmodule m k → ckDirac M = 0 → ckRightDirac M = 0 → M ∈ Submodule.span ℝ (twoSidedAxialCK m) :=
  @mem_span_twoSidedAxialCK

/-- **[PSS17b, Corollary 1], p. 10**: the polynomials (17) are left monogenic. -/
theorem corollary_1_left :
    ∀ {m : ℕ} {F : CKPolynomial m}, F ∈ twoSidedAxialCK m → ckDirac F = 0 :=
  @ckDirac_of_mem_twoSidedAxialCK

/-- **[PSS17b, Corollary 1], p. 10**: the polynomials (17) are right monogenic, their restrictions
satisfying `∂ₓg = g∂ₓ`. -/
theorem corollary_1_right :
    ∀ {m : ℕ} {F : CKPolynomial m}, F ∈ twoSidedAxialCK m → ckRightDirac F = 0 :=
  @ckRightDirac_of_mem_twoSidedAxialCK

/-- **[PSS17b, Corollary 1], p. 10**: the polynomials (17) are of the form (6), with `C = B`. -/
theorem corollary_1_axial :
    ∀ {m d l : ℕ} {P : CliffordPolynomial m},
      P ∈ homogeneousMonogenicSubmodule m d →
        (polyGradeProj m l : CliffordPolynomial m → CliffordPolynomial m) P = P →
          ∀ {g : CliffordPolynomial m},
            (g = P ∨ (∃ (n : ℕ), 1 ≤ n ∧ g = twoSidedAxialEven m d l n P) ∨ ∃ (n : ℕ), g = twoSidedAxialOdd m n P) →
              ∃ (A : (Fin 2 → ℝ) → ℝ) (B : (Fin 2 → ℝ) → ℝ) (D : (Fin 2 → ℝ) → ℝ),
                ContDiff ℝ ∞ A ∧
                  ContDiff ℝ ∞ B ∧
                    ContDiff ℝ ∞ D ∧
                      (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) (ckExtension g) =
                        twoSidedAxialMul m A B B D
                          ((cliffordPolynomialRealize m :
                              CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                            P) :=
  @exists_ckRealize_ckExtension_eq_twoSidedAxialMul

/-- **[PSS17b, Corollary 1], p. 10**: `Pₖ,ₗ` with `l`-vector values, polynomially and pointwise. -/
theorem corollary_1_grade :
    ∀ {m l : ℕ} {P : CliffordPolynomial m},
      (polyGradeProj m l : CliffordPolynomial m → CliffordPolynomial m) P = P ↔
        ∀ (x : EuclideanPoint m),
          (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) P x ∈
            euclideanGrade m l :=
  @polyGradeProj_eq_self_iff

/-! ## §3 -/

/-- **[PSS17b, p. 10]**: `(∂ₓ₀ + ∂ₓ) h(x₀, ⟨x, t⟩) = (1 + it) ∂ₓ₀h`, real part. -/
theorem section_3_plane_wave_re :
    ∀ {m : ℕ} {h : ℂ → ℂ} {t : EuclideanPoint m} {p : ℝ × EuclideanPoint m} {h' : ℂ},
      HasDerivAt h h' ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) p) →
        smoothCKDirac (fun (q : ℝ × EuclideanPoint m) ↦ re (h ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) q)) • 1) p =
          re h' • 1 -
            im h' •
              (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m)) t :=
  @smoothCKDirac_re_planeWave

/-- **[PSS17b, p. 10]**: `(∂ₓ₀ + ∂ₓ) h(x₀, ⟨x, t⟩) = (1 + it) ∂ₓ₀h`, imaginary part. -/
theorem section_3_plane_wave_im :
    ∀ {m : ℕ} {h : ℂ → ℂ} {t : EuclideanPoint m} {p : ℝ × EuclideanPoint m} {h' : ℂ},
      HasDerivAt h h' ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) p) →
        smoothCKDirac (fun (q : ℝ × EuclideanPoint m) ↦ im (h ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) q)) • 1) p =
          im h' • 1 +
            re h' •
              (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m)) t :=
  @smoothCKDirac_im_planeWave

/-- **[PSS17b, p. 10]**: `(1 − it) h(x₀, θ)` is a monogenic plane wave, real part. -/
theorem section_3_monogenic_plane_wave_re :
    ∀ {m : ℕ} {h : ℂ → ℂ} {t : EuclideanPoint m} {p : ℝ × EuclideanPoint m} {h' : ℂ},
      ∑ j : Fin m, t j ^ 2 = 1 →
        HasDerivAt h h' ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) p) →
          smoothCKDirac
              (fun (q : ℝ × EuclideanPoint m) ↦
                re (h ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) q)) • 1 +
                  im (h ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) q)) •
                    (CliffordAlgebra.ι (euclideanQuadraticForm m) :
                        (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                      t)
              p =
            0 :=
  @smoothCKDirac_planeWave_add

/-- **[PSS17b, p. 10]**: `(1 − it) h(x₀, θ)` is a monogenic plane wave, imaginary part. -/
theorem section_3_monogenic_plane_wave_im :
    ∀ {m : ℕ} {h : ℂ → ℂ} {t : EuclideanPoint m} {p : ℝ × EuclideanPoint m} {h' : ℂ},
      ∑ j : Fin m, t j ^ 2 = 1 →
        HasDerivAt h h' ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) p) →
          smoothCKDirac
              (fun (q : ℝ × EuclideanPoint m) ↦
                im (h ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) q)) • 1 -
                  re (h ((planeWaveVariable t : ℝ × EuclideanPoint m → ℂ) q)) •
                    (CliffordAlgebra.ι (euclideanQuadraticForm m) :
                        (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                      t)
              p =
            0 :=
  @smoothCKDirac_planeWave_sub

/-- **[PSS17b, Theorem 4], p. 10 (Funk–Hecke's formula)**, `m ≥ 3`. -/
theorem theorem_4 :
    ∀ {n : ℕ},
      3 ≤ n →
        ∀ {F : ℝ → ℝ},
          IntegrableOn (fun (t : ℝ) ↦ F t * (1 - t ^ 2) ^ (((↑n : ℝ) - 3) / 2)) (Ioo (-1) 1) volume →
            ∀ {k : ℕ} {Y : (↑(unitSphere n) : Type) → ℝ},
              Y ∈ sphericalHarmonicSubmodule n k →
                ∀ (η : (↑(unitSphere n) : Type)),
                  ∫ («ω» : (↑(unitSphere n) : Type)),
                      F (inner ℝ (↑«ω» : EuclideanSpace ℝ (Fin n)) (↑η : EuclideanSpace ℝ (Fin n))) *
                        Y «ω» ∂sphereMeasure n =
                    Y η * Measure.real (sphereMeasure (n - 1)) univ *
                        (Polynomial.eval 1 (gegenbauerPolynomial (((↑n : ℝ) - 2) / 2) k))⁻¹ *
                      ∫ (t : ℝ) in -1..1,
                        F t * Polynomial.eval t (gegenbauerPolynomial (((↑n : ℝ) - 2) / 2) k) *
                          (1 - t ^ 2) ^ (((↑n : ℝ) - 3) / 2) :=
  @integral_comp_inner_mul_sphericalHarmonic_of_integrableOn

/-- **[PSS17b, p. 11]**: `x Pₖ,ₗ` is harmonic. -/
theorem section_3_harmonic_x_P :
    ∀ {n k : ℕ} {f : CliffordPolynomial n},
      f ∈ homogeneousMonogenicSubmodule n k → PolynomialHarmonic (polynomialPosition f) :=
  @polynomialHarmonic_polynomialPosition

/-- **[PSS17b, p. 11]**: `Pₖ,ₗ x` is harmonic. -/
theorem section_3_harmonic_P_x :
    ∀ {m k l : ℕ} {Pp : CliffordPolynomial m},
      Pp ∈ homogeneousMonogenicSubmodule m k →
        (∀ (x : EuclideanPoint m),
            (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
              euclideanGrade m l) →
          PolynomialHarmonic (polynomialRightPosition Pp) :=
  @polynomialHarmonic_polynomialRightPosition

/-- **[PSS17b, p. 11]**: `Δₓ(x Pₖ,ₗ x) = 2∂ₓ(Pₖ,ₗ x)`. -/
theorem section_3_laplacian_x_P_x :
    ∀ {m k l : ℕ} {Pp : CliffordPolynomial m},
      Pp ∈ homogeneousMonogenicSubmodule m k →
        (∀ (x : EuclideanPoint m),
            (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
              euclideanGrade m l) →
          ∀ (y : EuclideanPoint m),
            smoothLaplacian
                (fun (z : EuclideanPoint m) ↦
                  (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                        z *
                      (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                        Pp z *
                    (CliffordAlgebra.ι (euclideanQuadraticForm m) :
                        (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                      z)
                y =
              2 •
                smoothDirac
                  (fun (z : EuclideanPoint m) ↦
                    (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp
                        z *
                      (CliffordAlgebra.ι (euclideanQuadraticForm m) :
                          (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                        z)
                  y :=
  @smoothLaplacian_position_mul_position

/-- **[PSS17b, p. 11]**: `2∂ₓ(Pₖ,ₗ x) = 2μₗ Pₖ,ₗ`. -/
theorem section_3_laplacian_x_P_x_mu :
    ∀ {m k l : ℕ} {Pp : CliffordPolynomial m},
      Pp ∈ homogeneousMonogenicSubmodule m k →
        (∀ (x : EuclideanPoint m),
            (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
              euclideanGrade m l) →
          ∀ (y : EuclideanPoint m),
            2 •
                smoothDirac
                  (fun (z : EuclideanPoint m) ↦
                    (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp
                        z *
                      (CliffordAlgebra.ι (euclideanQuadraticForm m) :
                          (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m))
                        z)
                  y =
              (2 * twoSidedMu m l) •
                (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp y :=
  @two_smul_smoothDirac_mul_position

/-- **[PSS17b, p. 11]**: `Δₓ(|x|² Pₖ,ₗ) = 2(2k + m) Pₖ,ₗ`. -/
theorem section_3_laplacian_normSq :
    ∀ {m k : ℕ} {Pp : CliffordPolynomial m},
      Pp ∈ homogeneousMonogenicSubmodule m k →
        ∀ (y : EuclideanPoint m),
          smoothLaplacian
              (fun (z : EuclideanPoint m) ↦
                euclideanNormSq z •
                  (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp z)
              y =
            (2 * (2 * (↑k : ℝ) + (↑m : ℝ))) •
              (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp y :=
  @smoothLaplacian_normSq_smul

/-- **[PSS17b, (18)], p. 11**: `x Pₖ,ₗ x = (x Pₖ,ₗ x − |x|² μₗ/(2k + m) Pₖ,ₗ) + |x|² μₗ/(2k + m)
Pₖ,ₗ`. -/
theorem equation_18 :
    ∀ {m : ℕ} (P : CliffordPolynomial m) (k l : ℕ) (y : EuclideanPoint m),
      (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m)) y *
            (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) P y *
          (CliffordAlgebra.ι (euclideanQuadraticForm m) : (Fin m → ℝ) → CliffordAlgebra (euclideanQuadraticForm m)) y =
        (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
            (twoSidedFischerHarmonic m k l P) y +
          (twoSidedMu m l / (2 * (↑k : ℝ) + (↑m : ℝ)) * euclideanNormSq y) •
            (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) P y :=
  @realize_position_mul_position

/-- **[PSS17b, (18)], p. 11**: the first bracket is homogeneous harmonic of degree `k + 2`. -/
theorem equation_18_harmonic :
    ∀ {m k l : ℕ} {Pp : CliffordPolynomial m},
      0 < m →
        Pp ∈ homogeneousMonogenicSubmodule m k →
          (∀ (x : EuclideanPoint m),
              (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
                euclideanGrade m l) →
            twoSidedFischerHarmonic m k l Pp ∈ homogeneousHarmonicSubmodule m (k + 2) :=
  @twoSidedFischerHarmonic_mem

/-- **[PSS17b, Theorem 5], p. 11**: `I_h` is left monogenic, real part. -/
theorem theorem_5_left_re :
    ∀ {m : ℕ} {Ξc : Set ℂ},
      IsOpen Ξc →
        (∀ z ∈ Ξc, ∀ a ∈ Icc (-1) 1, ((re z : ℝ) : ℂ) + ((a * im z : ℝ) : ℂ) * I ∈ Ξc) →
          ∀ {h : ℂ → ℂ},
            DifferentiableOn ℂ h Ξc →
              ∀ {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
                CliffordSmooth P →
                  SmoothCKMonogenicOnNhd (twoSidedPlaneWaveRe m h P) (radialAxialDomain m (planeToC ⁻¹' Ξc)) :=
  @smoothCKMonogenicOnNhd_twoSidedPlaneWaveRe

/-- **[PSS17b, Theorem 5], p. 11**: `I_h` is right monogenic, real part. -/
theorem theorem_5_right_re :
    ∀ {m : ℕ} {Ξc : Set ℂ},
      IsOpen Ξc →
        (∀ z ∈ Ξc, ∀ a ∈ Icc (-1) 1, ((re z : ℝ) : ℂ) + ((a * im z : ℝ) : ℂ) * I ∈ Ξc) →
          ∀ {h : ℂ → ℂ},
            DifferentiableOn ℂ h Ξc →
              ∀ {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
                CliffordSmooth P →
                  ∀ p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc), smoothCKRightDirac (twoSidedPlaneWaveRe m h P) p = 0 :=
  @smoothCKRightDirac_twoSidedPlaneWaveRe

/-- **[PSS17b, Theorem 5], p. 11**: `I_h` is left monogenic, imaginary part. -/
theorem theorem_5_left_im :
    ∀ {m : ℕ} {Ξc : Set ℂ},
      IsOpen Ξc →
        (∀ z ∈ Ξc, ∀ a ∈ Icc (-1) 1, ((re z : ℝ) : ℂ) + ((a * im z : ℝ) : ℂ) * I ∈ Ξc) →
          ∀ {h : ℂ → ℂ},
            DifferentiableOn ℂ h Ξc →
              ∀ {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
                CliffordSmooth P →
                  SmoothCKMonogenicOnNhd (twoSidedPlaneWaveIm m h P) (radialAxialDomain m (planeToC ⁻¹' Ξc)) :=
  @smoothCKMonogenicOnNhd_twoSidedPlaneWaveIm

/-- **[PSS17b, Theorem 5], p. 11**: `I_h` is right monogenic, imaginary part. -/
theorem theorem_5_right_im :
    ∀ {m : ℕ} {Ξc : Set ℂ},
      IsOpen Ξc →
        (∀ z ∈ Ξc, ∀ a ∈ Icc (-1) 1, ((re z : ℝ) : ℂ) + ((a * im z : ℝ) : ℂ) * I ∈ Ξc) →
          ∀ {h : ℂ → ℂ},
            DifferentiableOn ℂ h Ξc →
              ∀ {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
                CliffordSmooth P →
                  ∀ p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc), smoothCKRightDirac (twoSidedPlaneWaveIm m h P) p = 0 :=
  @smoothCKRightDirac_twoSidedPlaneWaveIm

/-- **[PSS17b, Theorem 5], p. 11**: `I_h = A_h Pₖ,ₗ + B_h x Pₖ,ₗ + C_h Pₖ,ₗ x + D_h x Pₖ,ₗ x`, `C_h
= B_h`, real part (`m ≥ 3`, `x ≠ 0`). -/
theorem theorem_5_re :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {Ξc : Set ℂ},
          (∀ z ∈ Ξc, ∀ a ∈ Icc (-1) 1, ((re z : ℝ) : ℂ) + ((a * im z : ℝ) : ℂ) * I ∈ Ξc) →
            ∀ {h : ℂ → ℂ},
              DifferentiableOn ℂ h Ξc →
                ∀ {k l : ℕ} {Pp : CliffordPolynomial m},
                  Pp ∈ homogeneousMonogenicSubmodule m k →
                    (∀ (x : EuclideanPoint m),
                        (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                            Pp x ∈
                          euclideanGrade m l) →
                      ∀ {p : ℝ × EuclideanPoint m},
                        p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc) →
                          Prod.snd p ≠ 0 →
                            twoSidedPlaneWaveRe m h
                                ((cliffordPolynomialRealize m :
                                    CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                                  Pp)
                                p =
                              twoSidedAxialMul m (fun (s : Fin 2 → ℝ) ↦ re (twoSidedPlaneWaveA m k l h s))
                                (fun (s : Fin 2 → ℝ) ↦ re (twoSidedPlaneWaveB m k h s))
                                (fun (s : Fin 2 → ℝ) ↦ re (twoSidedPlaneWaveB m k h s))
                                (fun (s : Fin 2 → ℝ) ↦ re (twoSidedPlaneWaveD m k h s))
                                ((cliffordPolynomialRealize m :
                                    CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                                  Pp)
                                p :=
  @twoSidedPlaneWaveRe_eq_twoSidedAxialMul

/-- **[PSS17b, Theorem 5], p. 11**: the same, imaginary part. -/
theorem theorem_5_im :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {Ξc : Set ℂ},
          (∀ z ∈ Ξc, ∀ a ∈ Icc (-1) 1, ((re z : ℝ) : ℂ) + ((a * im z : ℝ) : ℂ) * I ∈ Ξc) →
            ∀ {h : ℂ → ℂ},
              DifferentiableOn ℂ h Ξc →
                ∀ {k l : ℕ} {Pp : CliffordPolynomial m},
                  Pp ∈ homogeneousMonogenicSubmodule m k →
                    (∀ (x : EuclideanPoint m),
                        (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                            Pp x ∈
                          euclideanGrade m l) →
                      ∀ {p : ℝ × EuclideanPoint m},
                        p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc) →
                          Prod.snd p ≠ 0 →
                            twoSidedPlaneWaveIm m h
                                ((cliffordPolynomialRealize m :
                                    CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                                  Pp)
                                p =
                              twoSidedAxialMul m (fun (s : Fin 2 → ℝ) ↦ im (twoSidedPlaneWaveA m k l h s))
                                (fun (s : Fin 2 → ℝ) ↦ im (twoSidedPlaneWaveB m k h s))
                                (fun (s : Fin 2 → ℝ) ↦ im (twoSidedPlaneWaveB m k h s))
                                (fun (s : Fin 2 → ℝ) ↦ im (twoSidedPlaneWaveD m k h s))
                                ((cliffordPolynomialRealize m :
                                    CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                                  Pp)
                                p :=
  @twoSidedPlaneWaveIm_eq_twoSidedAxialMul

/-- **[PSS17b, p. 13]**: `C_k^ν(1) = Γ(2ν + k)/(k! Γ(2ν))`. -/
theorem example_1_gegenbauer_one :
    ∀ {ν : ℝ},
      0 < ν →
        ∀ (k : ℕ),
          Polynomial.eval 1 (gegenbauerPolynomial ν k) =
            Real.Gamma (2 * ν + (↑k : ℝ)) / ((↑(Nat.factorial k) : ℝ) * Real.Gamma (2 * ν)) :=
  @gegenbauerPolynomial_eval_one_eq_Gamma

/-- **[PSS17b, p. 13]**: `Γ(n/2) = √π (n − 2)!!/2^{(n−1)/2}` for odd `n`. -/
theorem example_1_gamma :
    ∀ {n : ℕ},
      Odd n → Real.Gamma ((↑n : ℝ) / 2) = √Real.pi * (↑(Nat.doubleFactorial (n - 2)) : ℝ) / 2 ^ (((↑n : ℝ) - 1) / 2) :=
  @Gamma_half_odd

/-- **[PSS17b, p. 13], as printed**: the display `Γ(n/2) = √π (n − 2)!!/2^{(n−1)/2}` fails for `n =
2`. -/
theorem example_1_gamma_printed :
    Real.Gamma ((↑2 : ℝ) / 2) ≠
      √Real.pi * (↑(Nat.doubleFactorial (2 - 2)) : ℝ) / 2 ^ (((↑2 : ℝ) - 1) / 2) :=
  @Gamma_half_ne_printed

/-- **[PSS17b, p. 13]**: Gegenbauer's integral `∫ e^{iat} C_k^ν(t)(1 − t²)^{ν−1/2} dt`, normalized
by `C_k^ν(1)`. -/
theorem example_1_gegenbauer_integral :
    ∀ {ν : ℝ},
      0 < ν →
        ∀ (k : ℕ) {a : ℝ},
          0 < a →
            (↑(Polynomial.eval 1 (gegenbauerPolynomial ν k))⁻¹ : ℂ) *
                ∫ (t : ℝ) in -1..1,
                  cexp (I * (↑a : ℂ) * (↑t : ℂ)) *
                    (((1 - t ^ 2) ^ (ν - 1 / 2) * Polynomial.eval t (gegenbauerPolynomial ν k) : ℝ) : ℂ) =
              ((√Real.pi * 2 ^ ν * Real.Gamma (ν + 1 / 2) * a ^ (-ν) * besselJ ((↑k : ℝ) + ν) a : ℝ) : ℂ) * I ^ k :=
  @integral_cexp_mul_gegenbauer_div_eval_one

/-- **[PSS17b, p. 13]**, corrected: `r^{−k}C_k(1)^{−1}∫ e^{irt} C_k(t)(1 − t²)^{(m−3)/2} dt = κₘ iᵏ
r^{−(k+m/2−1)} J_{k+m/2−1}(r)`, `κₘ = √π 2^{(m−2)/2}Γ((m − 1)/2)`. -/
theorem example_1_integral :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ (k : ℕ) {r : ℝ},
          0 < r →
            ((↑r : ℂ) ^ k)⁻¹ * (↑(Polynomial.eval 1 (gegenbauerPolynomial (((↑m : ℝ) - 2) / 2) k))⁻¹ : ℂ) *
                ∫ (t : ℝ) in -1..1,
                  cexp (I * (↑r : ℂ) * (↑t : ℂ)) *
                    ((Polynomial.eval t (gegenbauerPolynomial (((↑m : ℝ) - 2) / 2) k) *
                          (1 - t ^ 2) ^ (((↑m : ℝ) - 3) / 2) : ℝ) : ℂ) =
              ((planeWaveBesselConstant m * r ^ (-((↑k : ℝ) + (↑m : ℝ) / 2 - 1)) *
                      besselJ ((↑k : ℝ) + (↑m : ℝ) / 2 - 1) r : ℝ) : ℂ) *
                I ^ k :=
  @integral_cexp_mul_gegenbauer_planeWave

/-- **[PSS17b, p. 13]**: `κₘ = √(2π)(m − 3)!!` for odd `m`, the printed constant. -/
theorem example_1_constant_odd :
    ∀ {m : ℕ},
      3 ≤ m → Odd m → planeWaveBesselConstant m = √(2 * Real.pi) * (↑(Nat.doubleFactorial (m - 3)) : ℝ) :=
  @planeWaveBesselConstant_odd

/-- **[PSS17b, p. 13]**: `κₘ = π(m − 3)!!` for even `m`. -/
theorem example_1_constant_even :
    ∀ {m : ℕ},
      4 ≤ m → Even m → planeWaveBesselConstant m = Real.pi * (↑(Nat.doubleFactorial (m - 3)) : ℝ) :=
  @planeWaveBesselConstant_even

/-- **[PSS17b, p. 13], as printed**: the display with `√(2π)(m − 3)!!` fails for `m = 4`. -/
theorem example_1_integral_printed :
    (((1 : ℝ) ^ 0)⁻¹ : ℂ) * ((((gegenbauerPolynomial ((((4 : ℕ) : ℝ) - 2) / 2) 0).eval 1)⁻¹ : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (1 : ℝ) * t) *
          (((gegenbauerPolynomial ((((4 : ℕ) : ℝ) - 2) / 2) 0).eval t *
            (1 - t ^ 2) ^ ((((4 : ℕ) : ℝ) - 3) / 2) : ℝ) : ℂ) ≠
      ((√(2 * Real.pi) * (Nat.doubleFactorial (4 - 3) : ℝ) * (1 : ℝ) ^ (-(((0 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1)) *
        besselJ (((0 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1) 1 : ℝ) : ℂ) * Complex.I ^ 0 :=
  @integral_cexp_mul_gegenbauer_four_ne_printed

/-- **[PSS17b, Example 1], p. 13**: `B_h = κₘ iᵏ eˣ⁰ b(r)` for `h = e^{x+iy}`. -/
theorem example_1_B :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ (k : ℕ) (x₀ : ℝ) {r : ℝ},
          0 < r →
            twoSidedPlaneWaveB m k cexp (radialPlanePoint x₀ r) =
              ((planeWaveBesselConstant m * Real.exp x₀ * cylinderA₂ k m (fun (α s : ℝ) ↦ besselJ α s) r : ℝ) : ℂ) * I ^ k :=
  @twoSidedPlaneWaveB_exp

/-- **[PSS17b, Example 1], p. 13**: `D_h = κₘ iᵏ eˣ⁰ d(r)`. -/
theorem example_1_D :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ (k : ℕ) (x₀ : ℝ) {r : ℝ},
          0 < r →
            twoSidedPlaneWaveD m k cexp (radialPlanePoint x₀ r) =
              ((planeWaveBesselConstant m * Real.exp x₀ * cylinderA₃ k m (fun (α s : ℝ) ↦ besselJ α s) r : ℝ) : ℂ) * I ^ k :=
  @twoSidedPlaneWaveD_exp

/-- **[PSS17b, Example 1], p. 13**: `A_h = κₘ iᵏ eˣ⁰ a(r)`, through `(2ν/r)J_ν = J_{ν−1} + J_{ν+1}`.
-/
theorem example_1_A :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ (k l : ℕ) (x₀ : ℝ) {r : ℝ},
          0 < r →
            twoSidedPlaneWaveA m k l cexp (radialPlanePoint x₀ r) =
              ((planeWaveBesselConstant m * Real.exp x₀ * cylinderA₁ k m l (fun (α s : ℝ) ↦ besselJ α s) r : ℝ) : ℂ) * I ^ k :=
  @twoSidedPlaneWaveA_exp

/-- **[PSS17b, Example 1], p. 13**, corrected: `I_h = κₘ iᵏ eˣ⁰(a Pₖ,ₗ + b x Pₖ,ₗ + b Pₖ,ₗ x + d x
Pₖ,ₗ x)`, real part. -/
theorem example_1_re :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l : ℕ} {Pp : CliffordPolynomial m},
          Pp ∈ homogeneousMonogenicSubmodule m k →
            (∀ (x : EuclideanPoint m),
                (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
                  euclideanGrade m l) →
              ∀ {p : ℝ × EuclideanPoint m},
                Prod.snd p ≠ 0 →
                  twoSidedPlaneWaveRe m cexp
                      ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                        Pp)
                      p =
                    twoSidedAxialMul m
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * re (I ^ k) * Real.exp (t 0) *
                          cylinderA₁ k m l (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * re (I ^ k) * Real.exp (t 0) *
                          cylinderA₂ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * re (I ^ k) * Real.exp (t 0) *
                          cylinderA₂ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * re (I ^ k) * Real.exp (t 0) *
                          cylinderA₃ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                        Pp)
                      p :=
  @twoSidedPlaneWaveRe_exp

/-- **[PSS17b, Example 1], p. 13**, corrected, imaginary part. -/
theorem example_1_im :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l : ℕ} {Pp : CliffordPolynomial m},
          Pp ∈ homogeneousMonogenicSubmodule m k →
            (∀ (x : EuclideanPoint m),
                (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
                  euclideanGrade m l) →
              ∀ {p : ℝ × EuclideanPoint m},
                Prod.snd p ≠ 0 →
                  twoSidedPlaneWaveIm m cexp
                      ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                        Pp)
                      p =
                    twoSidedAxialMul m
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * im (I ^ k) * Real.exp (t 0) *
                          cylinderA₁ k m l (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * im (I ^ k) * Real.exp (t 0) *
                          cylinderA₂ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * im (I ^ k) * Real.exp (t 0) *
                          cylinderA₂ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      (fun (t : Fin 2 → ℝ) ↦
                        planeWaveBesselConstant m * im (I ^ k) * Real.exp (t 0) *
                          cylinderA₃ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                      ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                        Pp)
                      p :=
  @twoSidedPlaneWaveIm_exp

/-- **[PSS17b, Example 1], p. 13**, as printed, for odd `m`. -/
theorem example_1_odd :
    ∀ {m : ℕ},
      3 ≤ m →
        Odd m →
          ∀ {k l : ℕ} {Pp : CliffordPolynomial m},
            Pp ∈ homogeneousMonogenicSubmodule m k →
              (∀ (x : EuclideanPoint m),
                  (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp
                      x ∈
                    euclideanGrade m l) →
                ∀ {p : ℝ × EuclideanPoint m},
                  Prod.snd p ≠ 0 →
                    twoSidedPlaneWaveRe m cexp
                        ((cliffordPolynomialRealize m :
                            CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                          Pp)
                        p =
                      twoSidedAxialMul m
                        (fun (t : Fin 2 → ℝ) ↦
                          √(2 * Real.pi) * (↑(Nat.doubleFactorial (m - 3)) : ℝ) * re (I ^ k) * Real.exp (t 0) *
                            cylinderA₁ k m l (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                        (fun (t : Fin 2 → ℝ) ↦
                          √(2 * Real.pi) * (↑(Nat.doubleFactorial (m - 3)) : ℝ) * re (I ^ k) * Real.exp (t 0) *
                            cylinderA₂ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                        (fun (t : Fin 2 → ℝ) ↦
                          √(2 * Real.pi) * (↑(Nat.doubleFactorial (m - 3)) : ℝ) * re (I ^ k) * Real.exp (t 0) *
                            cylinderA₂ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                        (fun (t : Fin 2 → ℝ) ↦
                          √(2 * Real.pi) * (↑(Nat.doubleFactorial (m - 3)) : ℝ) * re (I ^ k) * Real.exp (t 0) *
                            cylinderA₃ k m (fun (α s : ℝ) ↦ besselJ α s) (t 1))
                        ((cliffordPolynomialRealize m :
                            CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                          Pp)
                        p :=
  @twoSidedPlaneWaveRe_exp_odd

/-- **[PSS17b, p. 13]**: `∫₀¹ t^{k+2ρ} C_k^ν(t)(1 − t²)^{ν−1/2} dt`, `ρ ∈ ℕ`. -/
theorem example_2_moment :
    ∀ {ν : ℝ},
      0 < ν →
        ∀ (k ρ : ℕ),
          ∫ (t : ℝ) in 0..1, t ^ (k + 2 * ρ) * Polynomial.eval t (gegenbauerPolynomial ν k) * (1 - t ^ 2) ^ (ν - 1 / 2) =
            Real.Gamma (2 * ν + (↑k : ℝ)) * Real.Gamma (2 * (↑ρ : ℝ) + (↑k : ℝ) + 1) * Real.Gamma (ν + 1 / 2) *
                Real.Gamma ((↑ρ : ℝ) + 1 / 2) /
              (2 ^ (k + 1) * Real.Gamma (2 * ν) * Real.Gamma (2 * (↑ρ : ℝ) + 1) * (↑(Nat.factorial k) : ℝ) *
                Real.Gamma ((↑k : ℝ) + ν + (↑ρ : ℝ) + 1)) :=
  @integral_zero_one_pow_mul_gegenbauer

/-- **[PSS17b, Example 2], p. 13**: `B_h(0, r) = C_h(0, r) = 0` for `h = (x + iy)^{k+2n}`. -/
theorem example_2_B :
    ∀ {m : ℕ},
      3 ≤ m → ∀ (k n : ℕ) (r : ℝ), twoSidedPlaneWaveB m k (fun (z : ℂ) ↦ z ^ (k + 2 * n)) (radialPlanePoint 0 r) = 0 :=
  @twoSidedPlaneWaveB_pow_even

/-- **[PSS17b, Example 2], p. 13**, corrected: `I_h = c CK[αₙ,ₗ|x|²ⁿPₖ,ₗ + |x|²ⁿ⁻²xPₖ,ₗx]` for `h =
(x + iy)^{k+2n}`, `n ≥ 1`, real part. -/
theorem example_2_even_re :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l n : ℕ},
          1 ≤ n →
            ∀ {Pp : CliffordPolynomial m},
              Pp ∈ homogeneousMonogenicSubmodule m k →
                (∀ (x : EuclideanPoint m),
                    (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp
                        x ∈
                      euclideanGrade m l) →
                  ∀ (p : ℝ × EuclideanPoint m),
                    twoSidedPlaneWaveRe m (fun (z : ℂ) ↦ z ^ (k + 2 * n))
                        ((cliffordPolynomialRealize m :
                            CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                          Pp)
                        p =
                      (twoSidedPlaneWaveEvenConstant m k n * re (I ^ k)) •
                        (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m)
                          (ckExtension (twoSidedAxialEven m k l n Pp)) p :=
  @twoSidedPlaneWaveRe_pow_even

/-- **[PSS17b, Example 2], p. 13**, corrected, imaginary part. -/
theorem example_2_even_im :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l n : ℕ},
          1 ≤ n →
            ∀ {Pp : CliffordPolynomial m},
              Pp ∈ homogeneousMonogenicSubmodule m k →
                (∀ (x : EuclideanPoint m),
                    (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp
                        x ∈
                      euclideanGrade m l) →
                  ∀ (p : ℝ × EuclideanPoint m),
                    twoSidedPlaneWaveIm m (fun (z : ℂ) ↦ z ^ (k + 2 * n))
                        ((cliffordPolynomialRealize m :
                            CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                          Pp)
                        p =
                      (twoSidedPlaneWaveEvenConstant m k n * im (I ^ k)) •
                        (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m)
                          (ckExtension (twoSidedAxialEven m k l n Pp)) p :=
  @twoSidedPlaneWaveIm_pow_even

/-- **[PSS17b, Example 2], p. 14**, corrected: `I_h = c CK[|x|²ⁿ(xPₖ,ₗ + Pₖ,ₗx)]` for `h = (x +
iy)^{k+2n+1}`, real part. -/
theorem example_2_odd_re :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l n : ℕ} {Pp : CliffordPolynomial m},
          Pp ∈ homogeneousMonogenicSubmodule m k →
            (∀ (x : EuclideanPoint m),
                (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
                  euclideanGrade m l) →
              ∀ (p : ℝ × EuclideanPoint m),
                twoSidedPlaneWaveRe m (fun (z : ℂ) ↦ z ^ (k + 2 * n + 1))
                    ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                      Pp)
                    p =
                  (twoSidedPlaneWaveOddConstant m k n * re (I ^ k)) •
                    (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m)
                      (ckExtension (twoSidedAxialOdd m n Pp)) p :=
  @twoSidedPlaneWaveRe_pow_odd

/-- **[PSS17b, Example 2], p. 14**, corrected, imaginary part. -/
theorem example_2_odd_im :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l n : ℕ} {Pp : CliffordPolynomial m},
          Pp ∈ homogeneousMonogenicSubmodule m k →
            (∀ (x : EuclideanPoint m),
                (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
                  euclideanGrade m l) →
              ∀ (p : ℝ × EuclideanPoint m),
                twoSidedPlaneWaveIm m (fun (z : ℂ) ↦ z ^ (k + 2 * n + 1))
                    ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                      Pp)
                    p =
                  (twoSidedPlaneWaveOddConstant m k n * im (I ^ k)) •
                    (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m)
                      (ckExtension (twoSidedAxialOdd m n Pp)) p :=
  @twoSidedPlaneWaveIm_pow_odd

/-- **[PSS17b, Example 2], p. 13**, `n = 0`: `I_h = c₀ Pₖ,ₗ` for `h = (x + iy)ᵏ`, real part. -/
theorem example_2_zero_re :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l : ℕ} {Pp : CliffordPolynomial m},
          Pp ∈ homogeneousMonogenicSubmodule m k →
            (∀ (x : EuclideanPoint m),
                (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
                  euclideanGrade m l) →
              ∀ (p : ℝ × EuclideanPoint m),
                twoSidedPlaneWaveRe m (fun (z : ℂ) ↦ z ^ k)
                    ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                      Pp)
                    p =
                  (twoSidedPlaneWaveZeroConstant m k l * re (I ^ k)) •
                    (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) (ckExtension Pp) p :=
  @twoSidedPlaneWaveRe_pow_zero

/-- **[PSS17b, Example 2], p. 13**, `n = 0`, imaginary part. -/
theorem example_2_zero_im :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k l : ℕ} {Pp : CliffordPolynomial m},
          Pp ∈ homogeneousMonogenicSubmodule m k →
            (∀ (x : EuclideanPoint m),
                (cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m) Pp x ∈
                  euclideanGrade m l) →
              ∀ (p : ℝ × EuclideanPoint m),
                twoSidedPlaneWaveIm m (fun (z : ℂ) ↦ z ^ k)
                    ((cliffordPolynomialRealize m : CliffordPolynomial m → EuclideanPoint m → EuclideanCliffordAlgebra m)
                      Pp)
                    p =
                  (twoSidedPlaneWaveZeroConstant m k l * im (I ^ k)) •
                    (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) (ckExtension Pp) p :=
  @twoSidedPlaneWaveIm_pow_zero

/-- **[PSS17b, Example 2], p. 13, as printed**: the first constant fails (`m = 3`, `k = 0`, `n =
1`). -/
theorem example_2_even_printed :
    twoSidedPlaneWaveD 3 0 (fun (z : ℂ) ↦ z ^ 2) (radialPlanePoint 0 1) ≠
      ((2 * √(2 * Real.pi) / 15 : ℝ) : ℂ) :=
  @twoSidedPlaneWaveD_sq_ne_printed

/-- **[PSS17b, Example 2], p. 14, as printed**: the second constant fails (`m = 3`, `k = n = 0`). -/
theorem example_2_odd_printed :
    twoSidedPlaneWaveB 3 0 (fun (z : ℂ) ↦ z ^ 1) (radialPlanePoint 0 1) ≠
      ((√(2 * Real.pi) / 3 : ℝ) : ℂ) :=
  @twoSidedPlaneWaveB_id_ne_printed

/-- **[PSS17b, Remark 3], p. 14**, corrected: every two-sided monogenic homogeneous polynomial is a
finite sum of `I_h`, `h = (x + iy)^{k+2n}`, `(x + iy)^{k+2n+1}`, and constant pseudoscalars (`m ≥
3`). -/
theorem remark_3 :
    ∀ {m : ℕ},
      3 ≤ m →
        ∀ {k : ℕ} {M : CKPolynomial m},
          M ∈ homogeneousCKSubmodule m k →
            ckDirac M = 0 →
              ckRightDirac M = 0 →
                (ckRealize m : CKPolynomial m → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) M ∈
                  Submodule.span ℝ
                    (twoSidedPlaneWavePowers m ∪
                      {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m |
                        ∃ a ∈ euclideanGrade m m, F = fun _ ↦ a}) :=
  @ckRealize_mem_span_twoSidedPlaneWavePowers

/-- **[PSS17b, Remark 3], p. 14, as printed**: fails for `m = 4` (the constant pseudoscalar). -/
theorem remark_3_printed :
    ¬∀ (k : ℕ),
        ∀ M ∈ homogeneousCKSubmodule 4 k,
          ckDirac M = 0 →
            ckRightDirac M = 0 →
              (ckRealize 4 : CKPolynomial 4 → ℝ × EuclideanPoint 4 → EuclideanCliffordAlgebra 4) M ∈
                Submodule.span ℝ (twoSidedPlaneWavePowers 4) :=
  @not_forall_ckRealize_mem_span_twoSidedPlaneWavePowers_printed

/-! ## §4 -/

/-- **[PSS17b, (19)], p. 14**: `[(M + (x/r)N)Pₖ,ₗ](∂ₓ₀ − ∂ₓ)` is of the form (6) with `A = ∂ₓ₀M −
μₗN/r`, `B = ∂ₓ₀N/r`, `C = −∂ᵣM/r`, `D = −∂ᵣ(N/r)/r`. -/
theorem equation_19 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {M N : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 1 M Ξ →
                ContDiffOn ℝ 1 N Ξ →
                  EqOn (smoothCKRightConjugateDirac (radialAxialMul m M N P))
                    (twoSidedAxialMul m (fun (t : Fin 2 → ℝ) ↦ coordDeriv 0 M t - twoSidedMu m l * (N t / t 1))
                      (fun (t : Fin 2 → ℝ) ↦ coordDeriv 0 N t / t 1) (fun (t : Fin 2 → ℝ) ↦ -(coordDeriv 1 M t / t 1))
                      (fun (t : Fin 2 → ℝ) ↦ -(coordDeriv 1 (fun (s : Fin 2 → ℝ) ↦ N s / s 1) t / t 1)) P)
                    (radialAxialDomain m Ξ) :=
  @smoothCKRightConjugateDirac_radialAxialMul

/-- **[PSS17b, p. 14]**: `B = C`, from the second equation of (4). -/
theorem equation_19_B_eq_C :
    ∀ {Ξ : Set (Fin 2 → ℝ)} {M N : (Fin 2 → ℝ) → ℝ},
      (∀ t ∈ Ξ, coordDeriv 0 N t + coordDeriv 1 M t = 0) → ∀ t ∈ Ξ, -(coordDeriv 1 M t / t 1) = coordDeriv 0 N t / t 1 :=
  @vekua_coeff_eq

/-- **[PSS17b, p. 14]**: `[(M + (x/r)N)Pₖ,ₗ](∂ₓ₀ − ∂ₓ)` is axial two-sided monogenic (`M`, `N` twice
continuously differentiable). -/
theorem section_4_two_sided :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            ∀ {M N : (Fin 2 → ℝ) → ℝ},
              ContDiffOn ℝ 2 M Ξ →
                ContDiffOn ℝ 2 N Ξ →
                  (∀ t ∈ Ξ, coordDeriv 0 M t - coordDeriv 1 N t = (2 * (↑k : ℝ) + (↑m : ℝ) - 1) / t 1 * N t) →
                    (∀ t ∈ Ξ, coordDeriv 0 N t + coordDeriv 1 M t = 0) →
                      SmoothCKMonogenicOnNhd (smoothCKRightConjugateDirac (radialAxialMul m M N P))
                          (radialAxialDomain m Ξ) ∧
                        ∀ p ∈ radialAxialDomain m Ξ,
                          smoothCKRightDirac (smoothCKRightConjugateDirac (radialAxialMul m M N P)) p = 0 :=
  @isTwoSidedMonogenic_smoothCKRightConjugateDirac_radialAxialMul

/-- **[PSS17b, Theorem 6], p. 14**: an axial two-sided monogenic `F` near `Ω` is `[(M +
(x/r)N)Pₖ,ₗ](∂ₓ₀ − ∂ₓ) + c Pₖ,ₗ`. -/
theorem theorem_6 :
    ∀ {m : ℕ} {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ}
      {P : EuclideanPoint m → EuclideanCliffordAlgebra m},
      IsOpen Ξ →
        (∀ t ∈ Ξ, 0 < t 1) →
          IsHomogeneousTwoSided k l P →
            1 ≤ l →
              l < m →
                ∀ {A B C D : (Fin 2 → ℝ) → ℝ},
                  ContDiffOn ℝ 1 A Ξ →
                    ContDiffOn ℝ 1 B Ξ →
                      ContDiffOn ℝ 1 C Ξ →
                        ContDiffOn ℝ 1 D Ξ →
                          (SmoothCKMonogenicOnNhd (twoSidedAxialMul m A B C D P) (radialAxialDomain m Ξ) ∧
                              ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A B C D P) p = 0) →
                            ∀ {a₁ b₁ a₂ b₂ : ℝ},
                              {t : Fin 2 → ℝ | t 0 ∈ Icc a₁ b₁ ∧ t 1 ∈ Icc a₂ b₂} ⊆ Ξ →
                                ∃ (U : Set (Fin 2 → ℝ)),
                                  IsOpen U ∧
                                    U ⊆ Ξ ∧
                                      {t : Fin 2 → ℝ | t 0 ∈ Icc a₁ b₁ ∧ t 1 ∈ Icc a₂ b₂} ⊆ U ∧
                                        ∃ (M : (Fin 2 → ℝ) → ℝ) (N : (Fin 2 → ℝ) → ℝ),
                                          ContDiffOn ℝ 1 M U ∧
                                            ContDiffOn ℝ 1 N U ∧
                                              SmoothCKMonogenicOnNhd (radialAxialMul m M N P) (radialAxialDomain m U) ∧
                                                ∃ (c : ℝ),
                                                  ∀ p ∈ radialAxialDomain m U,
                                                    twoSidedAxialMul m A B C D P p -
                                                        smoothCKRightConjugateDirac (radialAxialMul m M N P) p =
                                                      c • P (Prod.snd p) :=
  @exists_radialAxialMul_sub_smoothCKRightConjugateDirac_eq_smul

/-- **[PSS17b, proof of Theorem 6], p. 15**: `∂ₓ₀M = −∫ (t²∂ₜD + (2k + m + 2)tD) dt + α′`. -/
theorem theorem_6_dM_integral :
    ∀ {k m : ℕ} {p q u v c : ℝ} {B D : (Fin 2 → ℝ) → ℝ},
      c ∈ Ioo u v →
        ContDiffOn ℝ 1 B (openPlaneBox p q u v) →
          (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * (↑k : ℝ) + (↑m : ℝ) + 2) * D t) →
            ∀ {α : ℝ → ℝ},
              ContDiffOn ℝ 1 α (Ioo p q) →
                ∀ {t : Fin 2 → ℝ},
                  t ∈ openPlaneBox p q u v →
                    coordDeriv 0 (vekuaPrimitive B c α) t =
                      (-∫ (s : ℝ) in c..t 1,
                            s ^ 2 * coordDeriv 1 D ![t 0, s] + (2 * (↑k : ℝ) + (↑m : ℝ) + 2) * (s * D ![t 0, s])) +
                        deriv α (t 0) :=
  @coordDeriv_zero_vekuaPrimitive_eq_integral

/-- **[PSS17b, proof of Theorem 6], p. 15**: `∂ₓ₀M = −(2k + m)∫ tD dt − [t²D] + α′`. -/
theorem theorem_6_dM :
    ∀ {k m : ℕ} {p q u v c : ℝ} {B D : (Fin 2 → ℝ) → ℝ},
      c ∈ Ioo u v →
        ContDiffOn ℝ 1 B (openPlaneBox p q u v) →
          ContDiffOn ℝ 1 D (openPlaneBox p q u v) →
            (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * (↑k : ℝ) + (↑m : ℝ) + 2) * D t) →
              ∀ {α : ℝ → ℝ},
                ContDiffOn ℝ 1 α (Ioo p q) →
                  ∀ {t : Fin 2 → ℝ},
                    t ∈ openPlaneBox p q u v →
                      coordDeriv 0 (vekuaPrimitive B c α) t =
                        (-(2 * (↑k : ℝ) + (↑m : ℝ)) * ∫ (s : ℝ) in c..t 1, s * D ![t 0, s]) -
                            (t 1 ^ 2 * D t - c ^ 2 * D ![t 0, c]) +
                          deriv α (t 0) :=
  @coordDeriv_zero_vekuaPrimitive_eq

/-- **[PSS17b, proof of Theorem 6], p. 15**: `∂ₓ₀N = r(∫ ∂ₜB dt + β′)`. -/
theorem theorem_6_dN_integral :
    ∀ {p q u v c : ℝ} {B D : (Fin 2 → ℝ) → ℝ},
      0 < u →
        c ∈ Ioo u v →
          ContDiffOn ℝ 1 D (openPlaneBox p q u v) →
            (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0) →
              ∀ {β : ℝ → ℝ},
                ContDiffOn ℝ 1 β (Ioo p q) →
                  ∀ {t : Fin 2 → ℝ},
                    t ∈ openPlaneBox p q u v →
                      coordDeriv 0 (vekuaPrimitiveN D c β) t =
                        t 1 * ((∫ (s : ℝ) in c..t 1, coordDeriv 1 B ![t 0, s]) + deriv β (t 0)) :=
  @coordDeriv_zero_vekuaPrimitiveN_eq_integral

/-- **[PSS17b, proof of Theorem 6], p. 15**: `∂ₓ₀N = r([B] + β′)`. -/
theorem theorem_6_dN :
    ∀ {p q u v c : ℝ} {B D : (Fin 2 → ℝ) → ℝ},
      0 < u →
        c ∈ Ioo u v →
          ContDiffOn ℝ 1 B (openPlaneBox p q u v) →
            ContDiffOn ℝ 1 D (openPlaneBox p q u v) →
              (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0) →
                ∀ {β : ℝ → ℝ},
                  ContDiffOn ℝ 1 β (Ioo p q) →
                    ∀ {t : Fin 2 → ℝ},
                      t ∈ openPlaneBox p q u v →
                        coordDeriv 0 (vekuaPrimitiveN D c β) t = t 1 * (B t - B ![t 0, c] + deriv β (t 0)) :=
  @coordDeriv_zero_vekuaPrimitiveN_eq

/-- **[PSS17b, proof of Theorem 6], p. 15**: the two Vekua residuals of `M`, `N`. -/
theorem theorem_6_residuals :
    ∀ {k m : ℕ} {p q u v c : ℝ} {B D : (Fin 2 → ℝ) → ℝ},
      0 < u →
        c ∈ Ioo u v →
          ContDiffOn ℝ 1 B (openPlaneBox p q u v) →
            ContDiffOn ℝ 1 D (openPlaneBox p q u v) →
              (∀ t ∈ openPlaneBox p q u v,
                  coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * (↑k : ℝ) + (↑m : ℝ) + 2) * D t) →
                (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0) →
                  ∀ {α β : ℝ → ℝ},
                    ContDiffOn ℝ 1 α (Ioo p q) →
                      ContDiffOn ℝ 1 β (Ioo p q) →
                        ∀ {t : Fin 2 → ℝ},
                          t ∈ openPlaneBox p q u v →
                            coordDeriv 0 (vekuaPrimitive B c α) t - coordDeriv 1 (vekuaPrimitiveN D c β) t =
                                (2 * (↑k : ℝ) + (↑m : ℝ) - 1) / t 1 * vekuaPrimitiveN D c β t +
                                  (deriv α (t 0) - (2 * (↑k : ℝ) + (↑m : ℝ)) * β (t 0) + c ^ 2 * D ![t 0, c]) ∧
                              coordDeriv 1 (vekuaPrimitive B c α) t + coordDeriv 0 (vekuaPrimitiveN D c β) t =
                                t 1 * (deriv β (t 0) - B ![t 0, c]) :=
  @vekuaPrimitive_vekua_residual

/-- **[PSS17b, proof of Theorem 6], p. 15**: `M`, `N` satisfy (4) iff `α′ − (2k + m)β = −a₂²D(x₀,
a₂)` and `β′ = B(x₀, a₂)`. -/
theorem theorem_6_vekua_iff :
    ∀ {k m : ℕ} {p q u v c : ℝ} {B D : (Fin 2 → ℝ) → ℝ},
      0 < u →
        c ∈ Ioo u v →
          ContDiffOn ℝ 1 B (openPlaneBox p q u v) →
            ContDiffOn ℝ 1 D (openPlaneBox p q u v) →
              (∀ t ∈ openPlaneBox p q u v,
                  coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * (↑k : ℝ) + (↑m : ℝ) + 2) * D t) →
                (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0) →
                  ∀ {α β : ℝ → ℝ},
                    ContDiffOn ℝ 1 α (Ioo p q) →
                      ContDiffOn ℝ 1 β (Ioo p q) →
                        ((∀ t ∈ openPlaneBox p q u v,
                            coordDeriv 0 (vekuaPrimitive B c α) t - coordDeriv 1 (vekuaPrimitiveN D c β) t =
                                (2 * (↑k : ℝ) + (↑m : ℝ) - 1) / t 1 * vekuaPrimitiveN D c β t ∧
                              coordDeriv 0 (vekuaPrimitiveN D c β) t + coordDeriv 1 (vekuaPrimitive B c α) t = 0) ↔
                          ∀ x ∈ Ioo p q,
                            deriv α x - (2 * (↑k : ℝ) + (↑m : ℝ)) * β x = -(c ^ 2 * D ![x, c]) ∧ deriv β x = B ![x, c]) :=
  @vekuaPrimitive_vekua_iff

end CliffordAnalysis.PSS17b
