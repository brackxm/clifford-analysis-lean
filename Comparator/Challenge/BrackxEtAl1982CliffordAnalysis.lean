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
# The comparator challenge: [BDS82]

Generated from `CliffordAnalysis/Literature/BrackxEtAl1982CliffordAnalysis.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set Filter Topology Metric

open scoped symmDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDS82

/-! ### §1: Clifford numbers -/

/-- **[BDS82, 1.3, (1.1)], p. 2**: the product on `A = C(V_{n,0})` is defined on the basis by
`e_A e_B = (−1)^{n(A∩B)} (−1)^{p(A,B)} e_{A△B}`, where `n(A) = #A`,
`p(A, B) = ∑_{j∈B} p(A, j)` and `p(A, j) = #{i ∈ A : i > j}`. -/
theorem equation_1_1 {n : ℕ} (A B : Finset (Fin n)) :
    euclideanCliffordMonomial n A * euclideanCliffordMonomial n B =
      ((-1 : ℝ) ^ (A ∩ B).card * (-1) ^ ∑ j ∈ B, (A.filter (fun i => j < i)).card) •
        euclideanCliffordMonomial n (A ∆ B) := sorry

/-- **[BDS82, 1.10], p. 7**: the involution `ā = (a*)†`, the combination of the inversion and the
reversion, is given on the basis by `ē_A = (−1)^{n(A)(n(A)+1)/2} e_A`. -/
theorem item_1_10 {n : ℕ} (A : Finset (Fin n)) :
    cliffordConj (euclideanCliffordMonomial n A) =
      ((-1 : ℝ) ^ (A.card * (A.card + 1) / 2)) • euclideanCliffordMonomial n A := sorry

/-! ### §8: the Cauchy kernel -/

/-- **[BDS82, 8.8 (i)], pp. 50–51**: the Cauchy kernel `E(x) = x̄/(ω_{m+1}|x|^{m+1})` is left
monogenic in `ℝ^{m+1}_0 = ℝ^{m+1} ∖ {0}`, `DE = 0` there. -/
theorem item_8_8_i (m : ℕ) :
    SmoothCKMonogenicOnNhd
      (fun x => ((sphereMeasure (m + 1)).real univ)⁻¹ • ckCauchyKernel m x) {x | x ≠ 0} := sorry

/-- **[BDS82, 8.8 (i)], pp. 50–51**: `ED = 0` in `ℝ^{m+1}_0`, the Cauchy kernel being right
monogenic there. -/
theorem item_8_8_i_right (m : ℕ) {x : ℝ × EuclideanPoint m} (hx : x ≠ 0) :
    smoothCKRightDirac
      (fun y => ((sphereMeasure (m + 1)).real univ)⁻¹ • ckCauchyKernel m y) x = 0 := sorry

/-- **[BDS82, 8.8 (i)], pp. 50–51**: `lim_{x → ∞} E(x) = 0`. -/
theorem item_8_8_i_limit {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (ckCoordinates fun x => ((sphereMeasure (m + 1)).real univ)⁻¹ • ckCauchyKernel m x)
      (cocompact _) (𝓝 0) := sorry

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
        ∫ u in ball a R, (ckCoordinates f ∘ ckSpaceEquiv m) u := sorry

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
        ((outerSphericalMonogenicSubmodule (m + 1) k).map (sphereRestrictFunction (m + 1))) := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDS82, 1.5], p. 4**, as printed: the outer product of a `1`-vector `u` and a `p`-vector
`v⁽ᵖ⁾`, `u ∧ v⁽ᵖ⁾ = ½(u ∧ v⁽ᵖ⁾ + (−1)ᵖ v⁽ᵖ⁾ u)`, fails for `p = 1`, `u = v⁽¹⁾ = e₁`: the left side
is `0`, the right `½`. -/
theorem item_1_5_printed {n : ℕ} (hn : 0 < n) :
    ∃ (u : Fin n → ℝ) (p : ℕ) (a : EuclideanCliffordAlgebra n), a ∈ euclideanGrade n p ∧
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) u) a ≠
        (2⁻¹ : ℝ) • (cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) u) a +
          ((-1 : ℝ) ^ p) • (a * CliffordAlgebra.ι (euclideanQuadraticForm n) u)) := sorry

/-- **[BDS82, 8.7, (8.2)], p. 50**, as printed: the first equality `Δ*_{m+1} = (Γ̃ − 1)` fails for
`m ≥ 2` on the constant `1`, where `Δ*_{m+1} 1 = 0` and `(Γ̃ − 1) 1 = (m − 1) 1` (the
Laplace–Beltrami operator multiplied by `r²`, on CK polynomials). -/
theorem equation_8_2_printed {m : ℕ} (hm : 2 ≤ m) :
    ∃ F : CKPolynomial m, ckLaplaceBeltrami F ≠ ckConjugateSphericalCauchyRiemann F - F := sorry

/-- **[BDS82, 11.1.2], p. 66**, as printed: Rodrigues' formula
`L_{k,m+1}(t) = (−1/2)^k Γ(m/2)/Γ(k + m/2) (1 − t²)^{(2−m)/2} (d/dt)^k (1 − t²)^{(k + (m − 2))/2}`,
the exponent read as typeset, fails at `m = 2`, `k = 1`, `t = 1/2`: the left side is `1/2`, the right
`1/(2√3)`. -/
theorem section_11_1_2_printed :
    (gegenbauerPolynomial ((((2 + 1 : ℕ) : ℝ) - 2) / 2) 1).eval (1 / 2) /
        (gegenbauerPolynomial ((((2 + 1 : ℕ) : ℝ) - 2) / 2) 1).eval 1 ≠
      (-1 / 2) ^ 1 * (Real.Gamma ((2 : ℝ) / 2) / Real.Gamma (1 + (2 : ℝ) / 2)) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ ((2 - (2 : ℝ)) / 2) *
        iteratedDeriv 1 (fun s : ℝ => (1 - s ^ 2) ^ (((1 : ℝ) + ((2 : ℝ) - 2)) / 2)) (1 / 2) := sorry

/-- **[BDS82, 11.4.4], p. 80**, as printed: the summary `W = D̄[H/|x|^{m+2−1}]` of the derivatives
of the Cauchy kernel fails at `k = 2` (in `ℝⁿ`, `n = m + 1 ≥ 3`, where the derivation gives
`|x|^{m+2k−1}`): for `l₁ = l₂` the first coordinate and `x` its unit vector, the two sides
differ. -/
theorem section_11_4_4_printed {n : ℕ} (hn : 3 ≤ n) :
    ∃ (i : Fin 2 → Fin n) (x : EuclideanPoint n), x ≠ 0 ∧
      smoothPartialWord (List.ofFn i) (cauchyKernel n) x ≠ (-((n : ℝ) - 2)⁻¹) • ∑ j,
        smoothScalarPartial j (fun y => MvPolynomial.eval y (cauchyKernelHarmonicPoly n i) *
          euclideanNormSq y ^ (-(n : ℝ) / 2)) x •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := sorry

/-- **[BDS82, 18.19, proof], p. 158**, as printed: from `μ ⋆ E(aᵢ) = 0` at one point
`aᵢ ∈ ωᵢ ∩ K`, "`ωᵢ` being connected and `μ ⋆ E` being an `A`-valued analytic function", `μ ⋆ E = 0`
in `ωᵢ`: the inference fails, an `A`-valued function analytic on a connected open set vanishing at
a point without vanishing there, `x ↦ x₀` on `ℝ^{n+1}` (coordinates indexed from `0`). -/
theorem item_18_19_printed (n : ℕ) :
    ¬ ∀ (ω : Set (EuclideanPoint (n + 1)))
      (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (a : EuclideanPoint (n + 1)),
        IsOpen ω → IsConnected ω → AnalyticOnNhd ℝ (cliffordCoordinates g) ω → a ∈ ω →
          g a = 0 → EqOn g 0 ω := sorry

/-- **[BDS82, 22.7], p. 173**, as printed: the indicatrix `F₁(x) = (−1)^{|β|} ∂_x^β E(a − x)` of
`T₁ f = ∂^β f(a)` equal to `∂_x^β E(x − a)` fails at `β = 0`, `a = 0` and `x` the first unit
vector, `E` being odd. -/
theorem item_22_7_printed {n : ℕ} :
    ∃ (β : Fin (n + 1) → ℕ) (a x : EuclideanPoint (n + 1)),
      (-1 : ℝ) ^ (∑ i, β i) •
          smoothPartialMulti β (fun t => fundamentalSolution (n + 1) (a - t)) x ≠
        smoothPartialMulti β (fun t => fundamentalSolution (n + 1) (t - a)) x := sorry

/-- **[BDS82, 22.8], p. 174**, as printed: `K ⊂ supp φ ⊂ ω_φ` for `φ ∈ Φ_j` fails for every such
`φ`: if `φ = 1` on the open `ω_φ ⊇ K_j ≠ ∅`, then `supp φ ⊄ ω_φ`. -/
theorem item_22_8_printed {n : ℕ} {K Ω : Set (EuclideanPoint (n + 1))} (hK : K.Nonempty)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hKV : K ⊆ V) (hφV : ∀ y ∈ V, φ y = 1) :
    ¬ tsupport φ ⊆ V := sorry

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
              euclideanCliffordCoordinateEquiv n c C) ^ 2 ∂sphereMeasure n := sorry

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
          ballFluxMul 0 (1 + 1 / 8) (fun _ => 1) f - ballFluxMul 0 (1 - 1 / 4) (fun _ => 1) f := sorry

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
              C * Real.exp ((R + ε) * |y 0|) := sorry

/-- **[BDS82, 33.15, proof], p. 293**, as printed: `Π*(R) = ⋂_{|R⃗|=R} Π(R⃗)` with the weights
`Rⱼ > 0` of 33.2 fails for `m ≥ 2` and `R > 0`: a point lies in every such `Π(R⃗)` but not in
`Π*(R)`. -/
theorem section_33_15_printed {m : ℕ} (hm : 2 ≤ m) {R : ℝ} (hR : 0 < R) :
    ∃ u : ℝ × EuclideanPoint m,
      (∀ t : EuclideanSpace ℝ (Fin m), (∀ j, 0 < euclideanSpaceEquiv m t j) → ‖t‖ = R →
        u ∈ radonDomain t) ∧ u ∉ radonDomainStar R := sorry

end CliffordAnalysis.Comparator.BDS82
