/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.RadialMeansCompleteness
public import CliffordAnalysis.CKSmooth.RadonDomainsOptimal
public import CliffordAnalysis.CKSmooth.SphericalCauchyRiemann
public import CliffordAnalysis.Euclidean.OuterProduct
public import CliffordAnalysis.FunctionTheory.CauchyKernelPartialHarmonic
public import CliffordAnalysis.Harmonic.RungeAnnihilator
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsDerivatives
public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionalsSphere
public import CliffordAnalysis.Spherical.SurfaceFischer
public import CliffordAnalysis.Transform.FourierGrowth

/-!
# [BDS82]: Clifford Analysis, a selection

F. Brackx, R. Delanghe and F. Sommen, *Clifford Analysis*, Research Notes in Mathematics 76,
Pitman, 1982.

A selection of the book's results, each stated as the book states it and proved by one
declaration of the library: those the paper's headline theorems cite, namely the product rule
(1.1) of the monomials (1.3) and their conjugation (1.10), the Cauchy kernel left and right
monogenic off the origin and vanishing at infinity (8.8 (i)), the mean value theorem (9.7) and
the decomposition of the surface spherical harmonics (28.8).  The book's other results the library
proves keep their rows in `references.md`.

The book's algebra is the universal Clifford algebra `A = C(V_{n,0})` (1.10, p. 7), with basis
`e_A = e_{h₁}⋯e_{h_r}`, `A = {h₁ < ⋯ < h_r} ⊆ {1, …, n}`, and `e_∅ = e₀` the identity (1.3,
p. 2): here `EuclideanCliffordAlgebra n` with `e_A` the monomial `euclideanCliffordMonomial n A`,
`A` a finset of `Fin n`, so that the generators `e_1, …, e_n` are indexed `0, …, n − 1`, an
order-preserving relabelling which changes neither `n(A) = #A` nor `p(A, B)`; `ē` is
`cliffordConj`.  Its functions live on `ℝ^{m+1}` with `x = ∑_{i=0}^m e_i x_i`, `e₀` the identity,
and `D = ∑_{i=0}^m e_i ∂_{x_i}` (8.1, 8.3, pp. 44–46): this is the library's CK model,
`ℝ × EuclideanPoint m` with `D` the operator `∂₀ + D` (`smoothCKDirac`, `smoothCKRightDirac` on
the right) and values in `EuclideanCliffordAlgebra m`, so with the book's `n = m`; the
`(m + 1)`-dimensional points of 9.7 are `EuclideanSpace ℝ (Fin (m + 1))`, read through
`ckSpaceEquiv m`, and `ω_{m+1}` is `(sphereMeasure (m + 1)).real univ`.

Where the formal statement departs from the book:

* the product rule (1.1) is stated for `A = C(V_{n,0})`, the book's `s = 0`, where its
  `n((A ∩ B) ∖ S)` is `n(A ∩ B)`; the general `C(V_{n,s})` is not formalized;
* the algebra of values is `C(V_{m,0})`, the book's `n = m`, where 8.1 allows any `n ≥ m`;
* "left monogenic" in 8.8 and 9.7 is smooth with `(∂₀ + D) f = 0` on an open set
  (`SmoothCKMonogenicOnNhd`), the book's being `C¹` (8.3); 8.8 (i)'s `E ∈ 𝒶(ℝ^{m+1}_0; A)`,
  real analyticity, is read as smoothness, its limit `lim_{x → ∞} E(x) = 0` is in coordinates, and
  `m ≥ 1`;
* in 9.7 the mean value is stated in coordinates, for `m ≥ 1`;
* 28.8 is stated in the library's model of the sphere, `S^m ⊂ ℝ^{m+1}` with
  `Cl_{0,m+1}`-valued functions and `D = ∑_{j=0}^m e_j ∂_{x_j}`, all `m + 1` generators squaring to
  `−1`, for the book's `A`-valued functions with `e₀` the identity, and for `m ≥ 1`; the theorem is
  stated in degree `k + 1` (in degree `0`, `Q_{−1} = 0`), as a sum and a disjointness, which is
  the book's unique decomposition; a surface spherical harmonic of order `k` is the restriction of
  a harmonic polynomial (`homogeneousHarmonicSubmodule`), a surface inner spherical monogenic the
  restriction of `M⁺(k)` (`sphericalMonogenicSubmodule`) and a surface outer one the restriction
  of an outer spherical monogenic, homogeneous of degree `−(k + m)`
  (`outerSphericalMonogenicSubmodule`);
* not restated: 8.8 (ii) (`E ∈ L¹_loc`, `DE = ED = δ`), which the paper's headline theorems do not
  cite from the book.

The section *Errata* states, for the book's errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25); the README's errors found in the
sources lists them with the corrected forms.

This file is the reference key for the results of [BDS82] it states: `references.md` points here
for them and records how the book was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped symmDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BDS82

/-! ### §1: Clifford numbers -/

/-- **[BDS82, 1.3, (1.1)], p. 2**: the product on `A = C(V_{n,0})` is defined on the basis by
`e_A e_B = (−1)^{n(A∩B)} (−1)^{p(A,B)} e_{A△B}`, where `n(A) = #A`,
`p(A, B) = ∑_{j∈B} p(A, j)` and `p(A, j) = #{i ∈ A : i > j}`. -/
theorem equation_1_1 {n : ℕ} (A B : Finset (Fin n)) :
    euclideanCliffordMonomial n A * euclideanCliffordMonomial n B =
      ((-1 : ℝ) ^ (A ∩ B).card * (-1) ^ ∑ j ∈ B, (A.filter (fun i => j < i)).card) •
        euclideanCliffordMonomial n (A ∆ B) :=
  euclideanCliffordMonomial_mul_eq_neg_one_pow A B

/-- **[BDS82, 1.10], p. 7**: the involution `ā = (a*)†`, the combination of the inversion and the
reversion, is given on the basis by `ē_A = (−1)^{n(A)(n(A)+1)/2} e_A`. -/
theorem item_1_10 {n : ℕ} (A : Finset (Fin n)) :
    cliffordConj (euclideanCliffordMonomial n A) =
      ((-1 : ℝ) ^ (A.card * (A.card + 1) / 2)) • euclideanCliffordMonomial n A :=
  cliffordConj_euclideanCliffordMonomial_eq_neg_one_pow A

/-! ### §8: the Cauchy kernel -/

/-- **[BDS82, 8.8 (i)], pp. 50–51**: the Cauchy kernel `E(x) = x̄/(ω_{m+1}|x|^{m+1})` is left
monogenic in `ℝ^{m+1}_0 = ℝ^{m+1} ∖ {0}`, `DE = 0` there. -/
theorem item_8_8_i (m : ℕ) :
    SmoothCKMonogenicOnNhd
      (fun x => ((sphereMeasure (m + 1)).real univ)⁻¹ • ckCauchyKernel m x) {x | x ≠ 0} :=
  smoothCKMonogenicOnNhd_smul_ckCauchyKernel _

/-- **[BDS82, 8.8 (i)], pp. 50–51**: `ED = 0` in `ℝ^{m+1}_0`, the Cauchy kernel being right
monogenic there. -/
theorem item_8_8_i_right (m : ℕ) {x : ℝ × EuclideanPoint m} (hx : x ≠ 0) :
    smoothCKRightDirac
      (fun y => ((sphereMeasure (m + 1)).real univ)⁻¹ • ckCauchyKernel m y) x = 0 :=
  smoothCKRightDirac_smul_ckCauchyKernel _ hx

/-- **[BDS82, 8.8 (i)], pp. 50–51**: `lim_{x → ∞} E(x) = 0`. -/
theorem item_8_8_i_limit {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (ckCoordinates fun x => ((sphereMeasure (m + 1)).real univ)⁻¹ • ckCauchyKernel m x)
      (cocompact _) (𝓝 0) :=
  tendsto_smul_ckCauchyKernel hm _

/-! ### §9: Cauchy's integral formula and its applications -/

/-- **[BDS82, 9.7], p. 54** (mean value theorem): if `f` is left monogenic in `Ω` and `a ∈ Ω`, then
`f(a) = (R^{m+1} V_{m+1})⁻¹ ∫_{B(a,R)} f(u) du` for each `R > 0` such that `B̄(a, R) ⊂ Ω`,
`V_{m+1} = ω_{m+1}/(m + 1)` the volume of the unit ball of `ℝ^{m+1}`. -/
theorem proposition_9_7 {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (ℝ × EuclideanPoint m)}
    (hΩ : IsOpen Ω) (hf : SmoothCKMonogenicOnNhd f Ω) {a : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ}
    (hR : 0 < R) (hB : closedBall a R ⊆ ckSpaceEquiv m ⁻¹' Ω) :
    (ckCoordinates f ∘ ckSpaceEquiv m) a =
      (R ^ (m + 1) * ((sphereMeasure (m + 1)).real univ / (m + 1 : ℕ)))⁻¹ •
        ∫ u in ball a R, (ckCoordinates f ∘ ckSpaceEquiv m) u :=
  ckCoordinates_eq_inv_smul_setIntegral_ball hm hΩ hf hR hB

/-! ### §28: analytic functions on the unit sphere -/

/-- **[BDS82, 28.8, Theorem], pp. 219–220**: each surface spherical harmonic `S_{k+1}` of order
`k + 1` is `S_{k+1} = P_{k+1} S_{k+1} + Q_k S_{k+1}`, decomposed in a unique way into the sum of a
surface inner spherical monogenic of order `k + 1` and a surface outer spherical monogenic of order
`k`. -/
theorem theorem_28_8 {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (homogeneousHarmonicSubmodule (m + 1) (k + 1)).map (sphereRestrict (m + 1)) =
        sphericalMonogenicSubmodule (m + 1) (k + 1) ⊔
          (outerSphericalMonogenicSubmodule (m + 1) k).map (sphereRestrictFunction (m + 1)) ∧
      Disjoint (sphericalMonogenicSubmodule (m + 1) (k + 1))
        ((outerSphericalMonogenicSubmodule (m + 1) k).map (sphereRestrictFunction (m + 1))) :=
  map_homogeneousHarmonicSubmodule_sphereRestrict (by omega) k

/-! ### Errata: the printed forms that fail -/

/-- **[BDS82, 1.5], p. 4**, as printed: the outer product of a `1`-vector `u` and a `p`-vector
`v⁽ᵖ⁾`, `u ∧ v⁽ᵖ⁾ = ½(u ∧ v⁽ᵖ⁾ + (−1)ᵖ v⁽ᵖ⁾ u)`, fails for `p = 1`, `u = v⁽¹⁾ = e₁`: the left side
is `0`, the right `½`. -/
theorem item_1_5_printed {n : ℕ} (hn : 0 < n) :
    ∃ (u : Fin n → ℝ) (p : ℕ) (a : EuclideanCliffordAlgebra n), a ∈ euclideanGrade n p ∧
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) u) a ≠
        (2⁻¹ : ℝ) • (cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) u) a +
          ((-1 : ℝ) ^ p) • (a * CliffordAlgebra.ι (euclideanQuadraticForm n) u)) :=
  exists_cliffordOuter_ι_ne_printed hn

/-- **[BDS82, 8.7, (8.2)], p. 50**, as printed: the first equality `Δ*_{m+1} = (Γ̃ − 1)` fails for
`m ≥ 2` on the constant `1`, where `Δ*_{m+1} 1 = 0` and `(Γ̃ − 1) 1 = (m − 1) 1` (the
Laplace–Beltrami operator multiplied by `r²`, on CK polynomials). -/
theorem equation_8_2_printed {m : ℕ} (hm : 2 ≤ m) :
    ∃ F : CKPolynomial m, ckLaplaceBeltrami F ≠ ckConjugateSphericalCauchyRiemann F - F :=
  exists_ckLaplaceBeltrami_ne_printed hm

/-- **[BDS82, 11.1.2], p. 66**, as printed: Rodrigues' formula
`L_{k,m+1}(t) = (−1/2)^k Γ(m/2)/Γ(k + m/2) (1 − t²)^{(2−m)/2} (d/dt)^k (1 − t²)^{(k + (m − 2))/2}`,
the exponent read as typeset, fails at `m = 2`, `k = 1`, `t = 1/2`: the left side is `1/2`, the right
`1/(2√3)`. -/
theorem section_11_1_2_printed :
    (gegenbauerPolynomial ((((2 + 1 : ℕ) : ℝ) - 2) / 2) 1).eval (1 / 2) /
        (gegenbauerPolynomial ((((2 + 1 : ℕ) : ℝ) - 2) / 2) 1).eval 1 ≠
      (-1 / 2) ^ 1 * (Real.Gamma ((2 : ℝ) / 2) / Real.Gamma (1 + (2 : ℝ) / 2)) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ ((2 - (2 : ℝ)) / 2) *
        iteratedDeriv 1 (fun s : ℝ => (1 - s ^ 2) ^ (((1 : ℝ) + ((2 : ℝ) - 2)) / 2)) (1 / 2) :=
  gegenbauerPolynomial_div_eval_one_ne_printedRodrigues

/-- **[BDS82, 11.4.4], p. 80**, as printed: the summary `W = D̄[H/|x|^{m+2−1}]` of the derivatives
of the Cauchy kernel fails at `k = 2` (in `ℝⁿ`, `n = m + 1 ≥ 3`, where the derivation gives
`|x|^{m+2k−1}`): for `l₁ = l₂` the first coordinate and `x` its unit vector, the two sides
differ. -/
theorem section_11_4_4_printed {n : ℕ} (hn : 3 ≤ n) :
    ∃ (i : Fin 2 → Fin n) (x : EuclideanPoint n), x ≠ 0 ∧
      smoothPartialWord (List.ofFn i) (cauchyKernel n) x ≠ (-((n : ℝ) - 2)⁻¹) • ∑ j,
        smoothScalarPartial j (fun y => MvPolynomial.eval y (cauchyKernelHarmonicPoly n i) *
          euclideanNormSq y ^ (-(n : ℝ) / 2)) x •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) :=
  exists_smoothPartialWord_cauchyKernel_ne_printed hn

/-- **[BDS82, 18.19, proof], p. 158**, as printed: from `μ ⋆ E(aᵢ) = 0` at one point
`aᵢ ∈ ωᵢ ∩ K`, "`ωᵢ` being connected and `μ ⋆ E` being an `A`-valued analytic function", `μ ⋆ E = 0`
in `ωᵢ`: the inference fails, an `A`-valued function analytic on a connected open set vanishing at
a point without vanishing there, `x ↦ x₀` on `ℝ^{n+1}` (coordinates indexed from `0`). -/
theorem item_18_19_printed (n : ℕ) :
    ¬ ∀ (ω : Set (EuclideanPoint (n + 1)))
      (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (a : EuclideanPoint (n + 1)),
        IsOpen ω → IsConnected ω → AnalyticOnNhd ℝ (cliffordCoordinates g) ω → a ∈ ω →
          g a = 0 → EqOn g 0 ω :=
  not_forall_eqOn_zero_of_analyticOnNhd_of_apply_eq_zero n

/-- **[BDS82, 22.7], p. 173**, as printed: the indicatrix `F₁(x) = (−1)^{|β|} ∂_x^β E(a − x)` of
`T₁ f = ∂^β f(a)` equal to `∂_x^β E(x − a)` fails at `β = 0`, `a = 0` and `x` the first unit
vector, `E` being odd. -/
theorem item_22_7_printed {n : ℕ} :
    ∃ (β : Fin (n + 1) → ℕ) (a x : EuclideanPoint (n + 1)),
      (-1 : ℝ) ^ (∑ i, β i) •
          smoothPartialMulti β (fun t => fundamentalSolution (n + 1) (a - t)) x ≠
        smoothPartialMulti β (fun t => fundamentalSolution (n + 1) (t - a)) x :=
  exists_smoothPartialMulti_fundamentalSolution_sub_ne

/-- **[BDS82, 22.8], p. 174**, as printed: `K ⊂ supp φ ⊂ ω_φ` for `φ ∈ Φ_j` fails for every such
`φ`: if `φ = 1` on the open `ω_φ ⊇ K_j ≠ ∅`, then `supp φ ⊄ ω_φ`. -/
theorem item_22_8_printed {n : ℕ} {K Ω : Set (EuclideanPoint (n + 1))} (hK : K.Nonempty)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hKV : K ⊆ V) (hφV : ∀ y ∈ V, φ y = 1) :
    ¬ tsupport φ ⊆ V :=
  not_tsupport_subset_of_mem_fantappieCutoffs hK hφ hV hKV hφV

/-- **[BDS82, 24.16], p. 191**, as printed:
`∫_{∂B_r} |f + gλ|₀² dS = 2ⁿ ∑_A ∫_{∂B_r} (f_A + ∑_{B△C=A} g_B λ_C)² dS` fails for `f = 1`,
`g = λ = e₁` and every `r > 0`: the left side is `0`, the right positive. -/
theorem item_24_16_printed {n : ℕ} (hn : 0 < n) :
    ∃ (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) (c : EuclideanCliffordAlgebra n),
      ∀ r : ℝ, 0 < r → sphereIntegralSq (fun x => f x + g x * c) r ≠
        2 ^ n * ∑ A, r ^ (n - 1) * ∫ ω, (cliffordCoordinatesL2 f
          (r • (ω : EuclideanSpace ℝ (Fin n))) A +
            ∑ B, ∑ C ∈ Finset.univ.filter (fun C => B ∆ C = A),
            cliffordCoordinatesL2 g (r • (ω : EuclideanSpace ℝ (Fin n))) B *
              euclideanCliffordCoordinateEquiv n c C) ^ 2 ∂sphereMeasure n :=
  exists_sphereIntegralSq_add_mul_ne hn

/-- **[BDS82, 28.6], p. 217**, as printed: "if `f ∈ M_(l)(ℝ^{m+1} ∖ S^m; A)_{→0}` then `T_f`
defined on `a_(l)(S^m; A)` by `⟨T_f, φ⟩ = ∫_{∂B(0,1+η)} φ dσ_x f − ∫_{∂B(0,1−ε)} φ dσ_x f` … is a
left analytic functional", `φ` right monogenic in `B(0, 1 + ε) ∖ B̄(0, 1 − ε)`, fails for `m = 2`:
for `φ = 1`, admissible with `ε = 1/2` and `ε = 1/4`, and `η = 1/8`, the two values differ. -/
theorem item_28_6_printed :
    ∃ f : EuclideanPoint 3 → EuclideanCliffordAlgebra 3,
      SmoothRightMonogenicOnNhd f {x | euclideanNorm x ≠ 1} ∧
        Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) ∧
        SmoothRightMonogenicOnNhd (fun _ => (1 : EuclideanCliffordAlgebra 3))
          (euclideanAnnulus 0 (1 - 1 / 2) (1 + 1 / 2)) ∧
        SmoothRightMonogenicOnNhd (fun _ => (1 : EuclideanCliffordAlgebra 3))
          (euclideanAnnulus 0 (1 - 1 / 4) (1 + 1 / 4)) ∧
        ballFluxMul 0 (1 + 1 / 8) (fun _ => 1) f - ballFluxMul 0 (1 - 1 / 2) (fun _ => 1) f ≠
          ballFluxMul 0 (1 + 1 / 8) (fun _ => 1) f - ballFluxMul 0 (1 - 1 / 4) (fun _ => 1) f :=
  exists_printedSphereAnalyticPairing_ne

/-- **[BDS82, 30.10], p. 249**, as printed: "for any `β ∈ ℕ^m`, `α ∈ ℕ^{m+1}` and `ε > 0` there
exists `C_{β,α,ε} > 0` such that for all `φ ∈ D_(r)(ℝ^m; A)`
`|x^β ∂^α_x Fφ(x)|₀ ≤ C_{β,α,ε} e^{(R+ε)|x₀|}`", with `R` read as a bound for the supports of the
`φ`, `R > 0`, fails: the constant depends on `φ`. -/
theorem item_30_10_printed {m : ℕ} {R : ℝ} (hR : 0 < R) :
    ¬ ∀ (L : List (Fin m)) (vs : List (EuclideanSpace ℝ (Fin (m + 1)))) (s : Finset (Fin m))
      (ε : ℝ), 0 < ε → ∃ C, ∀ u : EuclideanPoint m → EuclideanCliffordCoordinates m,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u →
        (∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R) →
        ∀ y : EuclideanSpace ℝ (Fin (m + 1)),
          (L.map fun j => |y j.succ|).prod * |iteratedDirDeriv vs
            (fun y => (ckCoordinates (cliffordFourier u) ∘ ckSpaceEquiv m) y s) y| ≤
              C * Real.exp ((R + ε) * |y 0|) :=
  not_forall_exists_forall_abs_iteratedDirDeriv_cliffordFourier_le hR

/-- **[BDS82, 33.15, proof], p. 293**, as printed: `Π*(R) = ⋂_{|R⃗|=R} Π(R⃗)` with the weights
`Rⱼ > 0` of 33.2 fails for `m ≥ 2` and `R > 0`: a point lies in every such `Π(R⃗)` but not in
`Π*(R)`. -/
theorem section_33_15_printed {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R) :
    ∃ u : ℝ × EuclideanPoint m,
      (∀ t : EuclideanSpace ℝ (Fin m), (∀ j, 0 < euclideanSpaceEquiv m t j) → ‖t‖ = R →
        u ∈ radonDomain t) ∧ u ∉ radonDomainStar R :=
  exists_mem_radonDomain_not_mem_radonDomainStar hm hR

end CliffordAnalysis.BDS82
