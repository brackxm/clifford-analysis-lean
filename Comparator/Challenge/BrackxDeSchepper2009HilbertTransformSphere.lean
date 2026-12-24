/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.SphereFourierComplements

/-!
# The comparator challenge: [BDeS09]

Generated from `CliffordAnalysis/Literature/BrackxDeSchepper2009HilbertTransformSphere.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeS09

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## §3: the Cauchy integral and the Hilbert transform -/

/-- **[BDeS09, §3], p. 3**: on the sphere the Cauchy kernel is `(x − ζ) ζ = 1 + x ζ`, `|ζ| = 1`. -/
theorem section_3_cauchy_kernel {ζ : EuclideanPoint m} (hζ : euclideanNormSq ζ = 1)
    (x : EuclideanPoint m) : ιₘ (x - ζ) * ιₘ ζ = 1 + ιₘ x * ιₘ ζ := sorry

/-- **[BDeS09, §3], p. 5, and (4.1), p. 7**: `f = C⁺[f] − C⁻[f]`, the jump of the Cauchy integral,
and `H[f] = C⁺[f] + C⁻[f]`. -/
theorem section_3_jump (f : CliffordSphereL2 m) :
    f = sphereCauchyPlus m f - sphereCauchyMinus m f ∧
      sphereHilbert m f = sphereCauchyPlus m f + sphereCauchyMinus m f := sorry

/-- **[BDeS09, (3.2)–(3.4)], pp. 4–5, with Theorem 4.1, p. 5** (the Plemelj–Sokhotzki formulae),
`m ≥ 3`: for `u` in `C_∞(S^{m−1})` the principal value
`H[u](ξ) = (2/a_m) Pv ∫ (1 + ξζ)/|1 + ξζ|ᵐ u(ζ) dS(ζ)` exists at every `ξ ∈ S^{m−1}`, the Cauchy
integral tends to `½u(ξ) + ½H[u](ξ)` from `B⁺` and to `−½u(ξ) + ½H[u](ξ)` from `B⁻`, and `H[u]` is
the Hilbert transform of `u` in `L₂(S^{m−1})`. -/
theorem section_3_plemelj_sokhotzki (hm : 3 ≤ m) {U : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : CliffordSmooth U) (u : C(unitSphere m, EuclideanCliffordCoordinates m))
    (hu : ∀ ζ, u ζ = euclideanCliffordCoordinateEquiv m (U (euclideanSpaceEquiv m ζ))) :
    ∃ Hu : unitSphere m → EuclideanCliffordAlgebra m,
      (∀ ξ : unitSphere m, Tendsto (fun ε : ℝ => euclideanCliffordCoordinateEquiv m ((2 : ℝ) • sphereIntegral fun ζ : unitSphere m =>
          {ζ : unitSphere m | ε < ‖(ζ : 𝔼) - ξ‖}.indicator (fun ζ =>
            (((sphereMeasure m).real Set.univ * ‖(ξ : 𝔼) - ζ‖ ^ m)⁻¹ • (1 + ιₘ (euclideanSpaceEquiv m ξ) * ιₘ (euclideanSpaceEquiv m ζ))) * U (euclideanSpaceEquiv m ζ)) ζ))
        (𝓝[>] 0) (𝓝 (euclideanCliffordCoordinateEquiv m (Hu ξ)))) ∧
      (∀ ξ : unitSphere m, Tendsto (fun x => euclideanCliffordCoordinateEquiv m (cauchyTransform m (sphereContinuousL2 m u) x))
        (𝓝[{x | euclideanNorm x < 1}] (euclideanSpaceEquiv m ξ))
        (𝓝 (euclideanCliffordCoordinateEquiv m ((1 / 2 : ℝ) • U (euclideanSpaceEquiv m ξ) + (1 / 2 : ℝ) • Hu ξ)))) ∧
      (∀ ξ : unitSphere m, Tendsto (fun x => euclideanCliffordCoordinateEquiv m (cauchyTransform m (sphereContinuousL2 m u) x))
        (𝓝[{x | 1 < euclideanNorm x}] (euclideanSpaceEquiv m ξ))
        (𝓝 (euclideanCliffordCoordinateEquiv m (-((1 / 2 : ℝ) • U (euclideanSpaceEquiv m ξ)) + (1 / 2 : ℝ) • Hu ξ)))) ∧
      ∀ᵐ ξ ∂sphereMeasure m,
        sphereL2Clifford (sphereHilbert m (sphereContinuousL2 m u)) ξ = Hu ξ := sorry

/-- **[BDeS09, §3], pp. 4–5**: the direct value of the double-layer potential with density `u` on
`S^{m−1}`, `W̃(ξ) = −(m − 2) ∫ (1 + ξ∘ζ)/|ξ − ζ|ᵐ u(ζ) dS(ζ)`, `ξ∘ζ = ½(ξζ + ζξ)`, is a continuous
function on `S^{m−1}`, for `u` the restriction of a smooth `U`, `m ≥ 2`. -/
theorem section_3_double_layer (hm : 2 ≤ m) {U : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : CliffordSmooth U) :
    Continuous fun ξ : unitSphere m => euclideanCliffordCoordinateEquiv m
      ((-((m : ℝ) - 2)) • sphereIntegral fun ζ : unitSphere m => (‖(ξ : 𝔼) - ζ‖ ^ m)⁻¹ •
        ((1 + (1 / 2 : ℝ) • (ιₘ (euclideanSpaceEquiv m ξ) * ιₘ (euclideanSpaceEquiv m ζ) +
          ιₘ (euclideanSpaceEquiv m ζ) * ιₘ (euclideanSpaceEquiv m ξ))) *
            U (euclideanSpaceEquiv m ζ))) := sorry

/-! ## §4: the Hardy spaces `H₂^±(S^{m−1})` -/

/-- **[BDeS09, Theorem 4.1 (i)], p. 5**: the Cauchy integral maps `L₂(S^{m−1})` into `H₂(B^±)`:
`C[f]` is monogenic in `B⁺`, monogenic in `B⁻` and vanishing at infinity, and its boundary values
are `C^±[f] = ±½ f + ½ H[f]`, `m ≥ 3`. -/
theorem theorem_4_1_i (hm : 3 ≤ m) (f : CliffordSphereL2 m) :
    (CliffordContDiffOn 2 (cauchyTransform m f) {y | euclideanNorm y < 1} ∧
      Set.EqOn (smoothDirac (cauchyTransform m f)) 0 {y | euclideanNorm y < 1}) ∧
    (CliffordContDiffOn 2 (cauchyTransform m f) {y | 1 < euclideanNorm y} ∧
      Set.EqOn (smoothDirac (cauchyTransform m f)) 0 {y | 1 < euclideanNorm y} ∧
      Tendsto (cliffordCoordinates (cauchyTransform m f)) (Filter.cocompact _) (𝓝 0)) ∧
    (∃ F : ℝ → C(unitSphere m, EuclideanCliffordCoordinates m),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere m, F r ω = euclideanCliffordCoordinateEquiv m
        (cauchyTransform m f (euclideanSpaceEquiv m (r • (ω : 𝔼))))) ∧
      Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[<] 1) (𝓝 (sphereCauchyPlus m f))) ∧
    (∃ F : ℝ → C(unitSphere m, EuclideanCliffordCoordinates m),
      (∀ r, 1 < r → ∀ ω : unitSphere m, F r ω = euclideanCliffordCoordinateEquiv m
        (cauchyTransform m f (euclideanSpaceEquiv m (r • (ω : 𝔼))))) ∧
      Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[>] 1) (𝓝 (sphereCauchyMinus m f))) := sorry

/-- **[BDeS09, Theorem 4.1 (ii)], p. 5**: the Cauchy transforms `C^±` are bounded linear operators
from `L₂(S^{m−1})` into `H₂^±(S^{m−1})`. -/
theorem theorem_4_1_ii (f : CliffordSphereL2 m) :
    sphereCauchyPlus m f ∈ hardyL2 m ∧ sphereCauchyMinus m f ∈ hardyOuterL2 m ∧
      ‖sphereCauchyPlus m f‖ ≤ ‖f‖ ∧ ‖sphereCauchyMinus m f‖ ≤ ‖f‖ := sorry

/-- **[BDeS09, Theorem 4.1 (iii)–(iv)], p. 6**: `H` is a bounded linear operator from
`L₂(S^{m−1})` onto `L₂(S^{m−1})`, and `H² = 1`. -/
theorem theorem_4_1_iii_iv :
    Function.Surjective (sphereHilbert m) ∧ ∀ f, sphereHilbert m (sphereHilbert m f) = f := sorry

/-- **[BDeS09, Theorem 4.1 (v)], p. 6**: `H₂^±(S^{m−1})` are the eigenspaces of `H` with
eigenvalues `±1`. -/
theorem theorem_4_1_v :
    (∀ f : CliffordSphereL2 m, sphereHilbert m f = f ↔ f ∈ hardyL2 m) ∧
      ∀ f : CliffordSphereL2 m, sphereHilbert m f = -f ↔ f ∈ hardyOuterL2 m := sorry

/-- **[BDeS09, §4], p. 6**: on the unit sphere `H* = H`, `H` is unitary, and the Cauchy transforms
`C^±` are self-adjoint. -/
theorem section_4_self_adjoint :
    IsSelfAdjoint (sphereHilbert m) ∧ (∀ f, ‖sphereHilbert m f‖ = ‖f‖) ∧
      IsSelfAdjoint (sphereCauchyPlus m) ∧ IsSelfAdjoint (sphereCauchyMinus m) := sorry

/-- **[BDeS09, Lemma 4.2], p. 6**: `g ∈ H₂⁺(S^{m−1})` iff (i) `C⁺[g] = g`, iff (ii) `C⁻[g] = 0`,
iff (iii) `H[g] = g`. -/
theorem lemma_4_2 {g : CliffordSphereL2 m} :
    (g ∈ hardyL2 m ↔ sphereCauchyPlus m g = g) ∧ (g ∈ hardyL2 m ↔ sphereCauchyMinus m g = 0) ∧
      (g ∈ hardyL2 m ↔ sphereHilbert m g = g) := sorry

/-- **[BDeS09, Lemma 4.3], p. 6**: `h ∈ H₂⁻(S^{m−1})` iff (i) `C⁻[h] = −h`, iff (ii) `C⁺[h] = 0`,
iff (iii) `H[h] = −h`. -/
theorem lemma_4_3 {h : CliffordSphereL2 m} :
    (h ∈ hardyOuterL2 m ↔ sphereCauchyMinus m h = -h) ∧
      (h ∈ hardyOuterL2 m ↔ sphereCauchyPlus m h = 0) ∧
      (h ∈ hardyOuterL2 m ↔ sphereHilbert m h = -h) := sorry

/-- **[BDeS09, §4], pp. 6, 9**: the constant `1` lies in `H₂⁺`, `H[1] = C⁺[1] = 1`, `C⁻[1] = 0`;
the normal `ν(ζ) = ζ` lies in `H₂⁻`, `C⁺[−ζ] = 0`, `C⁻[−ζ] = ζ` and `H[−ζ] = ζ`. -/
theorem section_4_constant_normal {one : CliffordSphereL2 m}
    (hone : one = sphereRestrictL2 m (CliffordPolynomial.ofClifford 1)) :
    one ∈ hardyL2 m ∧ sphereHilbert m one = one ∧ sphereCauchyPlus m one = one ∧
      sphereCauchyMinus m one = 0 ∧
      spherePositionL2 m one ∈ hardyOuterL2 m ∧
      sphereCauchyPlus m (-spherePositionL2 m one) = 0 ∧
      sphereCauchyMinus m (-spherePositionL2 m one) = spherePositionL2 m one ∧
      sphereHilbert m (-spherePositionL2 m one) = spherePositionL2 m one := sorry

/-- **[BDeS09, Proposition 4.4], p. 7**: the direct sum decomposition (4.1) is orthogonal:
`H₂⁺(S^{m−1})^⊥ = H₂⁻(S^{m−1})`, equivalently `H₂⁻(S^{m−1})^⊥ = H₂⁺(S^{m−1})`. -/
theorem proposition_4_4 : (hardyL2 m)ᗮ = hardyOuterL2 m ∧ (hardyOuterL2 m)ᗮ = hardyL2 m := sorry

/-- **[BDeS09, §4], p. 8**: the Cauchy transforms are the Szegő projections, `C⁺ = P` and
`C⁻ = −P^⊥`. -/
theorem section_4_szego_projections :
    sphereCauchyPlus m = (hardyL2 m).starProjection ∧
      sphereCauchyMinus m = -(hardyL2 m)ᗮ.starProjection := sorry

/-- **[BDeS09, §4], p. 8**: for `x = rω ∈ B⁺` the Cauchy kernel `C(ζ, x)` belongs to
`H₂⁺(S^{m−1})`, so the Szegő kernel is `S(ζ, x) = C(ζ, x)`, `m ≥ 3`. -/
theorem section_4_szego_kernel (hm : 3 ≤ m) (ω : unitSphere m) {r : ℝ} (hr : |r| < 1)
    (S : C(unitSphere m, EuclideanCliffordCoordinates m))
    (hS : ∀ η, S η = euclideanCliffordCoordinateEquiv m (cliffordConj
      ((((sphereMeasure m).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ m)⁻¹ •
        (1 + r • (ιₘ (euclideanSpaceEquiv m ω) * ιₘ (euclideanSpaceEquiv m η))))))) :
    sphereContinuousL2 m S ∈ hardyL2 m := sorry

/-- **[BDeS09, §4], p. 8**: `C[f](x) = C[P[f]](x)` for `x ∈ B⁺`, `m ≥ 3`. -/
theorem section_4_szego_reproducing (hm : 3 ≤ m) (f : CliffordSphereL2 m)
    {x : EuclideanPoint m} (hx : euclideanNorm x < 1) :
    cauchyTransform m (sphereCauchyPlus m f) x = cauchyTransform m f x := sorry

/-- **[BDeS09, §4], p. 8**: the Hermitean symmetry `S(y, x)‾ = S(x, y)` of the extended Szegő
kernel. -/
theorem section_4_szego_symmetry (x y : EuclideanPoint m) :
    cliffordConj ((euclideanNorm (y - x) ^ m)⁻¹ • (1 + ιₘ y * ιₘ x)) =
      (euclideanNorm (x - y) ^ m)⁻¹ • (1 + ιₘ x * ιₘ y) := sorry

/-- **[BDeS09, §4], p. 8**: `S(x, x) = 1/(1 − |x|²)^{m−1}` for `x ∈ B⁺`. -/
theorem section_4_szego_diagonal (hm : 1 ≤ m) {x : EuclideanPoint m}
    (hx : euclideanNormSq x < 1) :
    ((1 - euclideanNormSq x) ^ m)⁻¹ • (1 + ιₘ x * ιₘ x) =
      algebraMap ℝ (EuclideanCliffordAlgebra m) (1 / (1 - euclideanNormSq x) ^ (m - 1)) := sorry

/-- **[BDeS09, §4 (i)], p. 9**: for `h ∈ H₂⁻(S^{m−1})`, `C[h] = 0` in `B⁺`, `m ≥ 3`. -/
theorem section_4_i (hm : 3 ≤ m) {h : CliffordSphereL2 m} (hh : h ∈ hardyOuterL2 m)
    {x : EuclideanPoint m} (hx : euclideanNorm x < 1) : cauchyTransform m h x = 0 := sorry

/-- **[BDeS09, §4 (ii)], p. 9**: for `x = rω ∈ B⁻` the Cauchy kernel `C(ζ, x)` belongs to
`H₂⁺(S^{m−1})^⊥ = H₂⁻(S^{m−1})`, `m ≥ 3`. -/
theorem section_4_ii (hm : 3 ≤ m) (ω : unitSphere m) {r : ℝ} (hr : 1 < |r|)
    (S : C(unitSphere m, EuclideanCliffordCoordinates m))
    (hS : ∀ η, S η = euclideanCliffordCoordinateEquiv m (cliffordConj
      ((((sphereMeasure m).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ m)⁻¹ •
        (1 + r • (ιₘ (euclideanSpaceEquiv m ω) * ιₘ (euclideanSpaceEquiv m η))))))) :
    sphereContinuousL2 m S ∈ hardyOuterL2 m := sorry

/-- **[BDeS09, §4 (iii)], p. 9**: `(1/a_m) ∫ (x − ζ)/|x − ζ|ᵐ dS(ζ) = x/|x|ᵐ` for `x ∈ B⁻`,
`m ≥ 2`. -/
theorem section_4_iii (hm : 2 ≤ m) {x : EuclideanPoint m} (hx : 1 < euclideanNorm x) :
    (sphereIntegral fun ζ : unitSphere m =>
      ((sphereMeasure m).real Set.univ * euclideanNorm (x - euclideanSpaceEquiv m ζ) ^ m)⁻¹ •
        ιₘ (x - euclideanSpaceEquiv m ζ)) = (euclideanNorm x ^ m)⁻¹ • ιₘ x := sorry

/-- **[BDeS09, §4 (iv)], p. 10**: `H₂⁺(S^{m−1})^⊥ = ζ H₂⁺(S^{m−1}) = H₂⁻(S^{m−1})`. -/
theorem section_4_iv :
    (hardyL2 m)ᗮ = (hardyL2 m).map
        ((spherePositionL2 m).toLinearEquiv : CliffordSphereL2 m →ₗ[ℝ] CliffordSphereL2 m) ∧
      (hardyL2 m).map
        ((spherePositionL2 m).toLinearEquiv : CliffordSphereL2 m →ₗ[ℝ] CliffordSphereL2 m) =
        hardyOuterL2 m := sorry

/-- **[BDeS09, §4 (v)], p. 10**: the Garabedian kernel of the unit sphere,
`L(ζ, x) = ζ S(ζ, x) = (ζ − x)/|ζ − x|ᵐ = E(x − ζ)`. -/
theorem section_4_v {ζ : EuclideanPoint m} (hζ : euclideanNormSq ζ = 1) (x : EuclideanPoint m) :
    ιₘ ζ * ((euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x)) =
      (euclideanNorm (ζ - x) ^ m)⁻¹ • ιₘ (ζ - x) := sorry

/-- **[BDeS09, §4 (v)], p. 10**: the anti-symmetry `L(y, x) = −L(x, y)` of the extended
Garabedian kernel. -/
theorem section_4_v_antisymm (x y : EuclideanPoint m) :
    (euclideanNorm (y - x) ^ m)⁻¹ • ιₘ (y - x) = -((euclideanNorm (x - y) ^ m)⁻¹ • ιₘ (x - y)) := sorry

/-! ## §5: the Dirichlet problem -/

/-- **[BDeS09, §5], pp. 10–11**: `f = P[f] − ζP[ζf] = −ζP^⊥[ζf] + P^⊥[f]`,
`H[f] = P[f] + ζP[ζf] = −ζP^⊥[ζf] − P^⊥[f]`, `C⁺[f] = −ζP^⊥[ζf]` and `C⁻[f] = ζP[ζf]`. -/
theorem section_5_decomposition (f : CliffordSphereL2 m) :
    f = hardyProjection m f - spherePositionL2 m (hardyProjection m (spherePositionL2 m f)) ∧
    f = -spherePositionL2 m (hardyOuterProjection m (spherePositionL2 m f)) +
      hardyOuterProjection m f ∧
    sphereHilbert m f =
      hardyProjection m f + spherePositionL2 m (hardyProjection m (spherePositionL2 m f)) ∧
    sphereHilbert m f =
      -spherePositionL2 m (hardyOuterProjection m (spherePositionL2 m f)) -
        hardyOuterProjection m f ∧
    sphereCauchyPlus m f = -spherePositionL2 m (hardyOuterProjection m (spherePositionL2 m f)) ∧
    sphereCauchyMinus m f = spherePositionL2 m (hardyProjection m (spherePositionL2 m f)) := sorry

/-- **[BDeS09, §5], p. 12**: `P(x, ζ) = S(ζ, x) − L(ζ, x) x`. -/
theorem section_5_poisson (ζ x : EuclideanPoint m) :
    algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ m) =
      (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) -
        ((euclideanNorm (ζ - x) ^ m)⁻¹ • ιₘ (ζ - x)) * ιₘ x := sorry

/-- **[BDeS09, §5], p. 12**: `S(ζ, x) + L(ζ, x) x = Q̄(x, ζ)`,
`Q(x, ζ) = (1 − x² + 2xζ)/|ζ − x|ᵐ`. -/
theorem section_5_conj_poisson (ζ x : EuclideanPoint m) :
    (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) +
        ((euclideanNorm (ζ - x) ^ m)⁻¹ • ιₘ (ζ - x)) * ιₘ x =
      cliffordConj ((euclideanNorm (ζ - x) ^ m)⁻¹ •
        (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ ζ))) := sorry

/-- **[BDeS09, §5], p. 13**: `½ P(x, ζ) + ½ Q̄(x, ζ) = C(ζ, x)`. -/
theorem section_5_cauchy (ζ x : EuclideanPoint m) :
    (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ m) +
      (1 / 2 : ℝ) • cliffordConj ((euclideanNorm (ζ - x) ^ m)⁻¹ •
        (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ ζ))) =
      (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) := sorry

/-- **[BDeS09, §5], p. 13**: for `x ∈ B⁻`, `ζ C(ζ, x) x − C(ζ, x) = −P(x, ζ)` and
`ζ C(ζ, x) x + C(ζ, x) = Q̄(x, ζ)`, `|ζ| = 1`. -/
theorem section_5_exterior {ζ : EuclideanPoint m} (hζ : euclideanNormSq ζ = 1)
    (x : EuclideanPoint m) :
    ιₘ ζ * ((euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x)) * ιₘ x -
        (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) =
      -algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ m) ∧
    ιₘ ζ * ((euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x)) * ιₘ x +
        (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) =
      cliffordConj ((euclideanNorm (ζ - x) ^ m)⁻¹ •
        (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ ζ))) := sorry

/-- **[BDeS09, §5], pp. 11–12**: in `B⁺` the harmonic extensions of `f` and `H[f]` are the
Poisson integrals `f⁺ = C[P[f]] − x C[P[ζf]] = ⟨P(x, ζ), f⟩` and
`H[f]⁺ = C[P[f]] + x C[P[ζf]] = ⟨Q̄(x, ζ), f⟩`, `P(x, ζ) = (1/a_m)(1 + x²)/|ζ − x|ᵐ`,
`Q(x, ζ) = (1/a_m)(1 − x² + 2xζ)/|ζ − x|ᵐ`, `m ≥ 3`. -/
theorem section_5_harmonic_interior (hm : 3 ≤ m) (f : CliffordSphereL2 m) {x : EuclideanPoint m}
    (hx : euclideanNorm x < 1) :
    cauchyTransform m (hardyProjection m f) x -
        ιₘ x * cauchyTransform m (hardyProjection m (spherePositionL2 m f)) x =
      (sphereIntegral fun ζ : unitSphere m =>
        algebraMap ℝ (EuclideanCliffordAlgebra m)
          ((1 - euclideanNormSq x) / ((sphereMeasure m).real Set.univ *
            euclideanNorm (euclideanSpaceEquiv m ζ - x) ^ m)) * sphereL2Clifford f ζ) ∧
    cauchyTransform m (hardyProjection m f) x +
        ιₘ x * cauchyTransform m (hardyProjection m (spherePositionL2 m f)) x =
      (sphereIntegral fun ζ : unitSphere m =>
        ((sphereMeasure m).real Set.univ * euclideanNorm (euclideanSpaceEquiv m ζ - x) ^ m)⁻¹ •
          (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ (euclideanSpaceEquiv m ζ))) *
            sphereL2Clifford f ζ) := sorry

/-- **[BDeS09, §5], p. 13**: in `B⁻`, `f⁻ = x C[P^⊥[ζf]] − C[P^⊥[f]] = ⟨−P(x, ζ), f⟩` and
`H[f]⁻ = x C[P^⊥[ζf]] + C[P^⊥[f]] = ⟨Q̄(x, ζ), f⟩`, `m ≥ 3`. -/
theorem section_5_harmonic_exterior (hm : 3 ≤ m) (f : CliffordSphereL2 m) {x : EuclideanPoint m}
    (hx : 1 < euclideanNorm x) :
    ιₘ x * cauchyTransform m (hardyOuterProjection m (spherePositionL2 m f)) x -
        cauchyTransform m (hardyOuterProjection m f) x =
      -(sphereIntegral fun ζ : unitSphere m =>
        algebraMap ℝ (EuclideanCliffordAlgebra m)
          ((1 - euclideanNormSq x) / ((sphereMeasure m).real Set.univ *
            euclideanNorm (euclideanSpaceEquiv m ζ - x) ^ m)) * sphereL2Clifford f ζ) ∧
    ιₘ x * cauchyTransform m (hardyOuterProjection m (spherePositionL2 m f)) x +
        cauchyTransform m (hardyOuterProjection m f) x =
      (sphereIntegral fun ζ : unitSphere m =>
        ((sphereMeasure m).real Set.univ * euclideanNorm (euclideanSpaceEquiv m ζ - x) ^ m)⁻¹ •
          (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ (euclideanSpaceEquiv m ζ))) *
            sphereL2Clifford f ζ) := sorry

/-! ## §6: the Fourier expansion -/

/-- **[BDeS09, §6], p. 16**: the projection onto `M_k⁺`,
`P_k[f](ζ) = −(1/a_m) ζ ∫ {C_k^{m/2}(t) ζ − C_{k−1}^{m/2}(t) ω} f(ω) dS(ω)`, `t = ⟨ζ, ω⟩`, at `k + 1`,
`m ≥ 2`. -/
theorem section_6_projection_P (hm : 2 ≤ m) (k : ℕ) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inl (k + 1))).starProjection f =ᵐ[sphereMeasure m] fun ζ =>
      cliffordEuclideanCoord m
        (-(((sphereMeasure m).real Set.univ)⁻¹ • ιₘ (euclideanSpaceEquiv m ζ)) *
          sphereIntegral fun ω =>
            ((gegenbauerPolynomial ((m : ℝ) / 2) (k + 1)).eval (inner ℝ (ζ : 𝔼) ω) •
                ιₘ (euclideanSpaceEquiv m ζ) -
              (gegenbauerPolynomial ((m : ℝ) / 2) k).eval (inner ℝ (ζ : 𝔼) ω) •
                ιₘ (euclideanSpaceEquiv m ω)) * sphereL2Clifford f ω) := sorry

/-- **[BDeS09, §6], p. 16**: `P_0[f](ζ) = −(1/a_m) ζ ∫ C_0^{m/2}(t) ζ f(ω) dS(ω)` (`C_{−1} = 0`),
`m ≥ 1`. -/
theorem section_6_projection_P_zero (hm : 1 ≤ m) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inl 0)).starProjection f =ᵐ[sphereMeasure m] fun ζ =>
      cliffordEuclideanCoord m
        (-(((sphereMeasure m).real Set.univ)⁻¹ • ιₘ (euclideanSpaceEquiv m ζ)) *
          sphereIntegral fun ω =>
            ((gegenbauerPolynomial ((m : ℝ) / 2) 0).eval (inner ℝ (ζ : 𝔼) ω) •
                ιₘ (euclideanSpaceEquiv m ζ)) * sphereL2Clifford f ω) := sorry

/-- **[BDeS09, §6], p. 16**: the projection onto `M_k⁻ = ζ M_k⁺`,
`Q_k[f](ζ) = −(1/a_m) ∫ {C_k^{m/2}(t) ζ − C_{k−1}^{m/2}(t) ω} ω f(ω) dS(ω)`, at `k + 1`, `m ≥ 2`; the
paper prints a factor `ζ` in front of the integral (`section_6_projection_Q_printed`). -/
theorem section_6_projection_Q (hm : 2 ≤ m) (k : ℕ) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inr (k + 1))).starProjection f =ᵐ[sphereMeasure m] fun ζ =>
      cliffordEuclideanCoord m (-((sphereMeasure m).real Set.univ)⁻¹ • sphereIntegral fun ω =>
        (((gegenbauerPolynomial ((m : ℝ) / 2) (k + 1)).eval (inner ℝ (ζ : 𝔼) ω) •
            ιₘ (euclideanSpaceEquiv m ζ) -
          (gegenbauerPolynomial ((m : ℝ) / 2) k).eval (inner ℝ (ζ : 𝔼) ω) •
            ιₘ (euclideanSpaceEquiv m ω)) * ιₘ (euclideanSpaceEquiv m ω)) * sphereL2Clifford f ω) := sorry

/-- **[BDeS09, §6], p. 16**: `Q_0[f](ζ) = −(1/a_m) ∫ C_0^{m/2}(t) ζ ω f(ω) dS(ω)`, `m ≥ 1`. -/
theorem section_6_projection_Q_zero (hm : 1 ≤ m) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inr 0)).starProjection f =ᵐ[sphereMeasure m] fun ζ =>
      cliffordEuclideanCoord m (-((sphereMeasure m).real Set.univ)⁻¹ • sphereIntegral fun ω =>
        (((gegenbauerPolynomial ((m : ℝ) / 2) 0).eval (inner ℝ (ζ : 𝔼) ω) •
            ιₘ (euclideanSpaceEquiv m ζ)) * ιₘ (euclideanSpaceEquiv m ω)) * sphereL2Clifford f ω) := sorry

/-- **[BDeS09, §6], p. 16**, as printed: `Q_k[f](ζ) = −(1/a_m) ζ ∫ {C_k^{m/2}(t) ζ −
C_{k−1}^{m/2}(t) ω} ω f(ω) dS(ω)` fails at `k = 0`, `f = ζ`, `m ≥ 1`: the printed right-hand side
is `ζ Q_0[f](ζ)`. -/
theorem section_6_projection_Q_printed (hm : 1 ≤ m) :
    ¬ ∀ f : CliffordSphereL2 m, (sphericalDiracPiece m (.inr 0)).starProjection f =ᵐ[sphereMeasure m]
      fun ζ => cliffordEuclideanCoord m
        (-(((sphereMeasure m).real Set.univ)⁻¹ • ιₘ (euclideanSpaceEquiv m ζ)) *
          sphereIntegral fun ω =>
            (((gegenbauerPolynomial ((m : ℝ) / 2) 0).eval (inner ℝ (ζ : 𝔼) ω) •
              ιₘ (euclideanSpaceEquiv m ζ)) * ιₘ (euclideanSpaceEquiv m ω)) *
                sphereL2Clifford f ω) := sorry

/-- **[BDeS09, (6.5)], p. 16**: `H[f] = P₀[f] + ∑_{k≥1} P_k[f] − Q_{k−1}[f]`. -/
theorem equation_6_5 (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim (fun k => (sphericalDiracPiece m (.inl k)).starProjection f)
      (fun k => -(sphericalDiracPiece m (.inr k)).starProjection f) i) (sphereHilbert m f) := sorry

/-- **[BDeS09, Remark 6.1], p. 18**, in `B⁺`: the harmonic extensions of `f` and of `H[f]` (Poisson
integrals) are `f⁺(x) = P_0[f] + ∑_{k≥1} P_k[f](x) + x R_{k−1}[f](x)` and
`H[f]⁺(x) = P_0[f] + ∑_{k≥1} P_k[f](x) − x R_{k−1}[f](x)`, summed over `ℕ ⊕ ℕ` with `R_k[f]` at
`inr k`, `m ≥ 2`. -/
theorem remark_6_1_interior (hm : 2 ≤ m) (f : CliffordSphereL2 m) {x : EuclideanPoint m}
    (hx : euclideanNorm x < 1) :
    HasSum (fun i => (sphereMeasure m).real Set.univ • euclideanCliffordCoordinateEquiv m
        (Sum.elim (fun k => cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inl k) f) x)
          (fun k => ιₘ x * cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inr k) f) x)
          i))
      (ballPoissonIntegral (sphereL2Clifford f) x) ∧
    HasSum (fun i => (sphereMeasure m).real Set.univ • euclideanCliffordCoordinateEquiv m
        (Sum.elim (fun k => cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inl k) f) x)
          (fun k => -(ιₘ x *
            cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inr k) f) x)) i))
      (ballPoissonIntegral (sphereL2Clifford (sphereHilbert m f)) x) := sorry

/-- **[BDeS09, Remark 6.1], p. 18**, in `B⁻`: the harmonic extensions vanishing at infinity (Kelvin
inversions of the Poisson integrals) are `f⁻(x) = P_0[f]/r^{m−2} + ∑_{k≥1} P_k[f](x)/r^{m+2k−2} +
x R_{k−1}[f](x)/r^{m+2k−2}` and `H[f]⁻(x)` with `−x R_{k−1}[f](x)/r^{m+2k−2}`, `r = |x|`, `m ≥ 2`. -/
theorem remark_6_1_exterior (hm : 2 ≤ m) (f : CliffordSphereL2 m) {x : EuclideanPoint m}
    (hx : 1 < euclideanNorm x) :
    HasSum (fun i => (sphereMeasure m).real Set.univ • euclideanCliffordCoordinateEquiv m
        (Sum.elim (fun k => (euclideanNorm x ^ (m + 2 * k - 2))⁻¹ •
            cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inl k) f) x)
          (fun k => (euclideanNorm x ^ (m + 2 * k))⁻¹ •
            (ιₘ x * cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inr k) f) x)) i))
      ((euclideanNorm x ^ (m - 2))⁻¹ •
        ballPoissonIntegral (sphereL2Clifford f) ((euclideanNormSq x)⁻¹ • x)) ∧
    HasSum (fun i => (sphereMeasure m).real Set.univ • euclideanCliffordCoordinateEquiv m
        (Sum.elim (fun k => (euclideanNorm x ^ (m + 2 * k - 2))⁻¹ •
            cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inl k) f) x)
          (fun k => -((euclideanNorm x ^ (m + 2 * k))⁻¹ •
            (ιₘ x * cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inr k) f) x))) i))
      ((euclideanNorm x ^ (m - 2))⁻¹ •
        ballPoissonIntegral (sphereL2Clifford (sphereHilbert m f)) ((euclideanNormSq x)⁻¹ • x)) := sorry

/-- **[BDeS09, Remark 6.1], pp. 18–19**: `½(f⁺ + H[f]⁺)(x) = P_0[f] + ∑_{k≥1} r^k P_k[f](ζ)` in `B⁺`
and `½(f⁻ − H[f]⁻)(x) = ∑_{k≥1} ζ R_{k−1}[f](ζ)/r^{m+k−2}` in `B⁻`, `x = rζ`, written
`x R_{k−1}[f](x)/r^{m+2k−2}`, `m ≥ 2`. -/
theorem remark_6_1_monogenic (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    (∀ {x : EuclideanPoint m}, euclideanNorm x < 1 →
      HasSum (fun k => (sphereMeasure m).real Set.univ • euclideanCliffordCoordinateEquiv m
          (cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inl k) f) x))
        ((1 / 2 : ℝ) • (ballPoissonIntegral (sphereL2Clifford f) x +
          ballPoissonIntegral (sphereL2Clifford (sphereHilbert m f)) x))) ∧
    (∀ {x : EuclideanPoint m}, 1 < euclideanNorm x →
      HasSum (fun k => (sphereMeasure m).real Set.univ • euclideanCliffordCoordinateEquiv m
          ((euclideanNorm x ^ (m + 2 * k))⁻¹ •
            (ιₘ x * cliffordPolynomialRealize m (sphericalDiracPieceMonogenic m (.inr k) f) x)))
        ((1 / 2 : ℝ) • ((euclideanNorm x ^ (m - 2))⁻¹ •
          ballPoissonIntegral (sphereL2Clifford f) ((euclideanNormSq x)⁻¹ • x) -
          (euclideanNorm x ^ (m - 2))⁻¹ •
          ballPoissonIntegral (sphereL2Clifford (sphereHilbert m f))
            ((euclideanNormSq x)⁻¹ • x)))) := sorry

/-- **[BDeS09, Remark 6.1], p. 19**: the analytic signal `P[f] = ½(f + H[f]) = P_0[f] + ∑ P_k[f]`
and the anti-analytic signal `P^⊥[f] = ½(f − H[f]) = ∑ Q_{k−1}[f]`. -/
theorem remark_6_1_signals (f : CliffordSphereL2 m) :
    hardyProjection m f = (1 / 2 : ℝ) • (f + sphereHilbert m f) ∧
      HasSum (fun k => (sphericalDiracPiece m (.inl k)).starProjection f) (hardyProjection m f) ∧
    hardyOuterProjection m f = (1 / 2 : ℝ) • (f - sphereHilbert m f) ∧
      HasSum (fun k => (sphericalDiracPiece m (.inr k)).starProjection f)
        (hardyOuterProjection m f) := sorry

/-! ## §7: an alternative Hilbert transform -/

/-- **[BDeS09, Definition 7.1, (7.1)], p. 20**: the interior Hilbert transform
`H⁺[f] = ∑_{k≥1} (k/(m + k − 2)) P_k[f] − Q_{k−1}[f]`, `m ≥ 2`. -/
theorem definition_7_1 (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => ((k : ℝ) / ((m : ℝ) + k - 2)) •
        (sphericalDiracPiece m (.inl k)).starProjection f)
      (fun k : ℕ => -(sphericalDiracPiece m (.inr k)).starProjection f) i)
      (sphereInteriorHilbert m f) := sorry

/-- **[BDeS09, Proposition 7.2 (i)], p. 20**: `H⁺ : L₂(S^{m−1}) → L₂(S^{m−1})` is a self-adjoint
bounded linear operator, `m ≥ 2`. -/
theorem proposition_7_2_i (hm : 2 ≤ m) :
    (∀ f g : CliffordSphereL2 m, sphereInteriorHilbert m (f + g) =
      sphereInteriorHilbert m f + sphereInteriorHilbert m g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 m), sphereInteriorHilbert m (c • f) =
      c • sphereInteriorHilbert m f) ∧
    (∀ f : CliffordSphereL2 m, ‖sphereInteriorHilbert m f‖ ≤ ‖f‖) ∧
    (∀ f g : CliffordSphereL2 m,
      inner ℝ (sphereInteriorHilbert m f) g = inner ℝ f (sphereInteriorHilbert m g)) := sorry

/-- **[BDeS09, Proposition 7.2 (ii)], p. 20**: the harmonic extensions to `B⁺` of `f` and of
`H⁺[f]` add up to a left-monogenic function in `B⁺`, `m ≥ 3`. -/
theorem proposition_7_2_ii (hm : 3 ≤ m) (f : CliffordSphereL2 m) :
    CliffordContDiffOn 2 (fun x => (euclideanCliffordCoordinateEquiv m).symm
        (ballPoissonIntegral (sphereL2Clifford f) x +
          ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert m f)) x))
        {x | euclideanNorm x < 1} ∧
      Set.EqOn (smoothDirac fun x => (euclideanCliffordCoordinateEquiv m).symm
        (ballPoissonIntegral (sphereL2Clifford f) x +
          ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert m f)) x)) 0
        {x | euclideanNorm x < 1} := sorry

/-- **[BDeS09, Proposition 7.2 (iii)], p. 20**: the interior Hilbert transform of a constant
function on `S^{m−1}` is zero, `m ≥ 2`. -/
theorem proposition_7_2_iii (hm : 2 ≤ m) (a : EuclideanCliffordAlgebra m) :
    sphereInteriorHilbert m (sphereRestrictL2 m (CliffordPolynomial.ofClifford a)) = 0 := sorry

/-- **[BDeS09, Definition 7.3, (7.2)], p. 21**: the exterior Hilbert transform
`H⁻[f] = −P₀[f] + ∑_{k≥1} −P_k[f] + ((m + k − 2)/k) Q_{k−1}[f]`, `m ≥ 2`. -/
theorem definition_7_3 (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => -(sphericalDiracPiece m (.inl k)).starProjection f)
      (fun j : ℕ => (((m : ℝ) + j - 1) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece m (.inr j)).starProjection f) i)
      (sphereExteriorHilbert m f) := sorry

/-- **[BDeS09, Proposition 7.4 (i)], p. 21**: `H⁻ : L₂(S^{m−1}) → L₂(S^{m−1})` is a self-adjoint
bounded linear operator, `m ≥ 2`. -/
theorem proposition_7_4_i (hm : 2 ≤ m) :
    (∀ f g : CliffordSphereL2 m, sphereExteriorHilbert m (f + g) =
      sphereExteriorHilbert m f + sphereExteriorHilbert m g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 m), sphereExteriorHilbert m (c • f) =
      c • sphereExteriorHilbert m f) ∧
    (∀ f : CliffordSphereL2 m, ‖sphereExteriorHilbert m f‖ ≤ m * ‖f‖) ∧
    (∀ f g : CliffordSphereL2 m,
      inner ℝ (sphereExteriorHilbert m f) g = inner ℝ f (sphereExteriorHilbert m g)) := sorry

/-- **[BDeS09, Proposition 7.4 (ii)], p. 21**: the harmonic extensions to `B⁻`, vanishing at
infinity, of `f` and of `H⁻[f]` add up to a left-monogenic function in `B⁻`, vanishing at
infinity, `m ≥ 3`. -/
theorem proposition_7_4_ii (hm : 3 ≤ m) (f : CliffordSphereL2 m)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : g = fun x : EuclideanPoint m => (euclideanNorm x ^ (m - 2))⁻¹ •
      (euclideanCliffordCoordinateEquiv m).symm
        (ballPoissonIntegral (sphereL2Clifford f) ((euclideanNormSq x)⁻¹ • x) +
          ballPoissonIntegral (sphereL2Clifford (sphereExteriorHilbert m f))
            ((euclideanNormSq x)⁻¹ • x))) :
    CliffordContDiffOn 2 g {x | 1 < euclideanNorm x} ∧
      Set.EqOn (smoothDirac g) 0 {x | 1 < euclideanNorm x} ∧
      Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0) := sorry

/-- **[BDeS09, Proposition 7.4 (iii)], p. 21**: the exterior Hilbert transform of the constant
function `1` on `S^{m−1}` is `−1`, `m ≥ 2`. -/
theorem proposition_7_4_iii (hm : 2 ≤ m) :
    sphereExteriorHilbert m (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1)) =
      -sphereRestrictL2 m (CliffordPolynomial.ofClifford 1) := sorry

/-- **[BDeS09, §7], p. 22**: `F^± = f + H^±[f]` belong to `H₂^±(S^{m−1})`, the alternative analytic
signals, `m ≥ 2`. -/
theorem section_7_analytic_signals (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    f + sphereInteriorHilbert m f ∈ hardyL2 m ∧ f + sphereExteriorHilbert m f ∈ hardyOuterL2 m := sorry

end CliffordAnalysis.Comparator.BDeS09
