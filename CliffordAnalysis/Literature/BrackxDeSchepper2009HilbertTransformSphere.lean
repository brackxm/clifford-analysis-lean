/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereFourierComplements

/-!
# [BDeS09]: The Hilbert transform on the unit sphere in `ℝᵐ`

F. Brackx and H. De Schepper, "The Hilbert transform on the unit sphere in `ℝᵐ`," in I. Sabadini,
M. V. Shapiro and F. Sommen (eds.), *Hypercomplex Analysis*, Trends in Mathematics, Birkhäuser,
Basel, 2009, 11–36.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝ_{0,m}` (`EuclideanCliffordAlgebra m`), vectors
`x = ∑ eⱼxⱼ` (`CliffordAlgebra.ι`), the conjugation `ā` (`cliffordConj`), `L₂(S^{m−1})` with values
in `ℝ_{0,m}` (`CliffordSphereL2 m`), the Hardy spaces `H₂⁺(S^{m−1}) = M²` (`hardyL2`, the closed
span of the inner spherical monogenics) and `H₂⁻(S^{m−1}) = M_{0,2}` (`hardyOuterL2`, that of the
outer ones `ζ M_k`), the Szegő projections `P`, `P^⊥` (`hardyProjection`, `hardyOuterProjection`),
the Cauchy integral `C[f](x) = (1/a_m) ∫ (1 + xζ)/|x − ζ|ᵐ f(ζ) dS(ζ)` (`cauchyTransform`),
multiplication by `ζ` (`spherePositionL2`), the Hilbert transform `H` (`sphereHilbert`), the Cauchy
transforms `C^± = ±½ + ½H` (`sphereCauchyPlus`, `sphereCauchyMinus`), the projections `P_k`,
`Q_k` onto `M_k⁺` and `M_k⁻ = ζ M_k⁺` (`(sphericalDiracPiece m (.inl k)).starProjection`,
`(sphericalDiracPiece m (.inr k)).starProjection`), and the interior and exterior Hilbert
transforms `H^±` (`sphereInteriorHilbert`, `sphereExteriorHilbert`).

Where the formal statement departs from the paper:

* `H` is defined on `L₂(S^{m−1})` as `P − P^⊥`, the operator of (6.5), not as the principal value
  (3.4) on `C_∞(S^{m−1})` extended by density; that the two agree on smooth functions, with the
  Plemelj–Sokhotzki formulae (3.2)–(3.3), is `section_3_plemelj_sokhotzki`, `m ≥ 3`: a `C_∞`
  function `u` on `S^{m−1}` is the restriction of a smooth `U` on `ℝᵐ`, the principal value is the
  limit as `ε → 0⁺` of the integral over `|ζ − ξ| > ε`, and the limits of the Cauchy integral are
  taken in the coordinates `euclideanCliffordCoordinateEquiv`, from all directions;
* `H₂^±(S^{m−1})`, the closures of the boundary values of the functions monogenic in `B^±` and
  smooth up to the sphere, are the closed spans of the inner and outer spherical monogenics, which
  are the `L²` boundary values of the monogenic functions in `B^±` (`mem_hardyL2_iff`,
  `mem_hardyOuterL2_iff`, `Hardy/Boundary.lean`);
* the non-tangential boundary values of Theorem 4.1 (i) are read as radial limits in `L₂`
  (`r → 1∓` of `ω ↦ C[f](rω)`), and Theorem 4.1 (i) and the Szegő kernel are stated for `m ≥ 3`,
  the range of the library's Cauchy formula with `L₂` boundary values;
* "bounded linear" is the type `→L[ℝ]` or, for `H^±`, linearity with `‖H^± f‖ ≤ C ‖f‖`;
  "self-adjoint" and "unitary" are for the real inner product of `L₂(S^{m−1})`, the scalar part of
  the paper's `ℝ_{0,m}`-valued one;
* the constant function `1` is the restriction of the constant polynomial `1`, and the normal
  `ν(ζ) = ζ` is `ζ · 1`;
* the kernels of §§4–5 are stated without the factor `1/a_m` and with `|1 + ζx| = |ζ − x|` on the
  sphere: the Szegő kernel `S(ζ, x) = (1 + ζx)/|ζ − x|ᵐ`, the Garabedian kernel `L(ζ, x)`, the
  Poisson kernel `P(x, ζ) = (1 + x²)/|ζ − x|ᵐ = (1 − |x|²)/|ζ − x|ᵐ` and
  `Q(x, ζ) = (1 − x² + 2xζ)/|ζ − x|ᵐ`; the Szegő kernel of §4 at `x = rω` is the library's
  conjugated Cauchy kernel; `P = S − Lx`, `S + Lx = Q̄` and `½P + ½Q̄ = C` hold for every `ζ`,
  and are stated so;
* in (6.5) and in Definitions 7.1 and 7.3 the expansions are sums over `ℕ ⊕ ℕ`, `P_k` at `inl k`
  and `Q_j = Q_{k−1}` at `inr j`, `j = k − 1`, so the multiplier `(m + k − 2)/k` of Definition 7.3
  is `(m + j − 1)/(j + 1)`; in Definition 7.1 the term `k = 0`, `0/(m − 2)`, is `0`; in §7, `m ≥ 2`;
* consequence (ii) of §4, the harmonic extensions of §5 and Propositions 7.2 (ii), 7.4 (ii) are
  stated for `m ≥ 3`, the range of the library's Cauchy formula, and §4 (iii) for `m ≥ 2`; a
  harmonic extension is read as the paper reads it: `f^±` and `H[f]^±` as its combinations of
  Cauchy integrals, set equal to Poisson-type integrals, and in §7 the Poisson integral
  `ballPoissonIntegral` (without `1/a_m`) in `B⁺` and its Kelvin inversion
  `|x|^{2−m} P[·](x/|x|²)` in `B⁻`; a monogenic function is `C²` with `∂ₓg = 0`; the angular
  conjugacy of Propositions 7.2 (ii) and 7.4 (ii) is stated as the paper glosses it, the sum
  being left-monogenic;
* the direct value of the double layer in §3 is stated for `u` the restriction of a smooth `U`;
  the Gegenbauer formulae of §6 at `k + 1` and at `k = 0` (`C_{−1} = 0`), almost everywhere;
* Remark 6.1 reads `f^±` and `H[f]^±` as in §7: `f⁺`, `H[f]⁺` the Poisson integrals
  `ballPoissonIntegral` (without `1/a_m`, so each term carries `a_m`) of `f` and `H[f]`, `f⁻`, `H[f]⁻`
  their Kelvin inversions; its series are over `ℕ ⊕ ℕ`, `P_k[f](x)` at `inl k` and `x R_k[f](x)` at
  `inr k`, `R_k[f]` the spherical monogenic with `Q_k[f] = ζ R_k[f]`
  (`sphericalDiracPieceMonogenic`), in coordinates;
* not stated: the Kerzman–Stein operator, the Szegő kernel as reproducing kernel beyond
  `C[f] = C[P f]` in `B⁺`, the reproducing kernel `−C(ζ, x)` of `H₂⁻`, and §8 (the complex plane).

The paper prints `Q_k[f](ζ) = −(1/a_m) ζ ∫ {C_k^{m/2}(t) ζ − C_{k−1}^{m/2}(t) ω} ω f(ω) dS(ω)`, a
factor `ζ` too many: the right-hand side is `ζ Q_k[f](ζ)` (`section_6_projection_Q_printed`).

Each declaration's docstring gives the page of the 2008 preprint, 26 pp., the volume's
pp. 11–36. This file is [BDeS09]'s reference key: `references.md` points here and records how
the paper was read.
-/

@[expose] public section

noncomputable section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis.BDeS09

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## §3: the Cauchy integral and the Hilbert transform -/

/-- **[BDeS09, §3], p. 3**: on the sphere the Cauchy kernel is `(x − ζ) ζ = 1 + x ζ`, `|ζ| = 1`. -/
theorem section_3_cauchy_kernel {ζ : EuclideanPoint m} (hζ : euclideanNormSq ζ = 1)
    (x : EuclideanPoint m) : ιₘ (x - ζ) * ιₘ ζ = 1 + ιₘ x * ιₘ ζ :=
  ι_sub_mul_ι_of_normSq_eq_one hζ x

/-- **[BDeS09, §3], p. 5, and (4.1), p. 7**: `f = C⁺[f] − C⁻[f]`, the jump of the Cauchy integral,
and `H[f] = C⁺[f] + C⁻[f]`. -/
theorem section_3_jump (f : CliffordSphereL2 m) :
    f = sphereCauchyPlus m f - sphereCauchyMinus m f ∧
      sphereHilbert m f = sphereCauchyPlus m f + sphereCauchyMinus m f :=
  sphereCauchyPlus_sub_sphereCauchyMinus f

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
        sphereL2Clifford (sphereHilbert m (sphereContinuousL2 m u)) ξ = Hu ξ :=
  plemelj_sokhotzki hm hU u hu

/-- **[BDeS09, §3], pp. 4–5**: the direct value of the double-layer potential with density `u` on
`S^{m−1}`, `W̃(ξ) = −(m − 2) ∫ (1 + ξ∘ζ)/|ξ − ζ|ᵐ u(ζ) dS(ζ)`, `ξ∘ζ = ½(ξζ + ζξ)`, is a continuous
function on `S^{m−1}`, for `u` the restriction of a smooth `U`, `m ≥ 2`. -/
theorem section_3_double_layer (hm : 2 ≤ m) {U : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : CliffordSmooth U) :
    Continuous fun ξ : unitSphere m => euclideanCliffordCoordinateEquiv m
      ((-((m : ℝ) - 2)) • sphereIntegral fun ζ : unitSphere m => (‖(ξ : 𝔼) - ζ‖ ^ m)⁻¹ •
        ((1 + (1 / 2 : ℝ) • (ιₘ (euclideanSpaceEquiv m ξ) * ιₘ (euclideanSpaceEquiv m ζ) +
          ιₘ (euclideanSpaceEquiv m ζ) * ιₘ (euclideanSpaceEquiv m ξ))) *
            U (euclideanSpaceEquiv m ζ))) :=
  continuous_sphereDoubleLayer hm hU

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
      Tendsto (fun r => sphereContinuousL2 m (F r)) (𝓝[>] 1) (𝓝 (sphereCauchyMinus m f))) :=
  cauchyTransform_boundaryValues hm f

/-- **[BDeS09, Theorem 4.1 (ii)], p. 5**: the Cauchy transforms `C^±` are bounded linear operators
from `L₂(S^{m−1})` into `H₂^±(S^{m−1})`. -/
theorem theorem_4_1_ii (f : CliffordSphereL2 m) :
    sphereCauchyPlus m f ∈ hardyL2 m ∧ sphereCauchyMinus m f ∈ hardyOuterL2 m ∧
      ‖sphereCauchyPlus m f‖ ≤ ‖f‖ ∧ ‖sphereCauchyMinus m f‖ ≤ ‖f‖ :=
  sphereCauchy_mem_hardy f

/-- **[BDeS09, Theorem 4.1 (iii)–(iv)], p. 6**: `H` is a bounded linear operator from
`L₂(S^{m−1})` onto `L₂(S^{m−1})`, and `H² = 1`. -/
theorem theorem_4_1_iii_iv :
    Function.Surjective (sphereHilbert m) ∧ ∀ f, sphereHilbert m (sphereHilbert m f) = f :=
  sphereHilbert_surjective_involutive

/-- **[BDeS09, Theorem 4.1 (v)], p. 6**: `H₂^±(S^{m−1})` are the eigenspaces of `H` with
eigenvalues `±1`. -/
theorem theorem_4_1_v :
    (∀ f : CliffordSphereL2 m, sphereHilbert m f = f ↔ f ∈ hardyL2 m) ∧
      ∀ f : CliffordSphereL2 m, sphereHilbert m f = -f ↔ f ∈ hardyOuterL2 m :=
  sphereHilbert_eigenspaces

/-- **[BDeS09, §4], p. 6**: on the unit sphere `H* = H`, `H` is unitary, and the Cauchy transforms
`C^±` are self-adjoint. -/
theorem section_4_self_adjoint :
    IsSelfAdjoint (sphereHilbert m) ∧ (∀ f, ‖sphereHilbert m f‖ = ‖f‖) ∧
      IsSelfAdjoint (sphereCauchyPlus m) ∧ IsSelfAdjoint (sphereCauchyMinus m) :=
  sphereHilbert_selfAdjoint_unitary

/-- **[BDeS09, Lemma 4.2], p. 6**: `g ∈ H₂⁺(S^{m−1})` iff (i) `C⁺[g] = g`, iff (ii) `C⁻[g] = 0`,
iff (iii) `H[g] = g`. -/
theorem lemma_4_2 {g : CliffordSphereL2 m} :
    (g ∈ hardyL2 m ↔ sphereCauchyPlus m g = g) ∧ (g ∈ hardyL2 m ↔ sphereCauchyMinus m g = 0) ∧
      (g ∈ hardyL2 m ↔ sphereHilbert m g = g) :=
  mem_hardyL2_iff_sphereCauchy

/-- **[BDeS09, Lemma 4.3], p. 6**: `h ∈ H₂⁻(S^{m−1})` iff (i) `C⁻[h] = −h`, iff (ii) `C⁺[h] = 0`,
iff (iii) `H[h] = −h`. -/
theorem lemma_4_3 {h : CliffordSphereL2 m} :
    (h ∈ hardyOuterL2 m ↔ sphereCauchyMinus m h = -h) ∧
      (h ∈ hardyOuterL2 m ↔ sphereCauchyPlus m h = 0) ∧
      (h ∈ hardyOuterL2 m ↔ sphereHilbert m h = -h) :=
  mem_hardyOuterL2_iff_sphereCauchy

/-- **[BDeS09, §4], pp. 6, 9**: the constant `1` lies in `H₂⁺`, `H[1] = C⁺[1] = 1`, `C⁻[1] = 0`;
the normal `ν(ζ) = ζ` lies in `H₂⁻`, `C⁺[−ζ] = 0`, `C⁻[−ζ] = ζ` and `H[−ζ] = ζ`. -/
theorem section_4_constant_normal {one : CliffordSphereL2 m}
    (hone : one = sphereRestrictL2 m (CliffordPolynomial.ofClifford 1)) :
    one ∈ hardyL2 m ∧ sphereHilbert m one = one ∧ sphereCauchyPlus m one = one ∧
      sphereCauchyMinus m one = 0 ∧
      spherePositionL2 m one ∈ hardyOuterL2 m ∧
      sphereCauchyPlus m (-spherePositionL2 m one) = 0 ∧
      sphereCauchyMinus m (-spherePositionL2 m one) = spherePositionL2 m one ∧
      sphereHilbert m (-spherePositionL2 m one) = spherePositionL2 m one :=
  sphereHilbert_one_normal hone

/-- **[BDeS09, Proposition 4.4], p. 7**: the direct sum decomposition (4.1) is orthogonal:
`H₂⁺(S^{m−1})^⊥ = H₂⁻(S^{m−1})`, equivalently `H₂⁻(S^{m−1})^⊥ = H₂⁺(S^{m−1})`. -/
theorem proposition_4_4 : (hardyL2 m)ᗮ = hardyOuterL2 m ∧ (hardyOuterL2 m)ᗮ = hardyL2 m :=
  orthogonal_hardyL2_and_hardyOuterL2

/-- **[BDeS09, §4], p. 8**: the Cauchy transforms are the Szegő projections, `C⁺ = P` and
`C⁻ = −P^⊥`. -/
theorem section_4_szego_projections :
    sphereCauchyPlus m = (hardyL2 m).starProjection ∧
      sphereCauchyMinus m = -(hardyL2 m)ᗮ.starProjection :=
  sphereCauchy_eq_szegoProjections

/-- **[BDeS09, §4], p. 8**: for `x = rω ∈ B⁺` the Cauchy kernel `C(ζ, x)` belongs to
`H₂⁺(S^{m−1})`, so the Szegő kernel is `S(ζ, x) = C(ζ, x)`, `m ≥ 3`. -/
theorem section_4_szego_kernel (hm : 3 ≤ m) (ω : unitSphere m) {r : ℝ} (hr : |r| < 1)
    (S : C(unitSphere m, EuclideanCliffordCoordinates m))
    (hS : ∀ η, S η = euclideanCliffordCoordinateEquiv m (cliffordConj
      ((((sphereMeasure m).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ m)⁻¹ •
        (1 + r • (ιₘ (euclideanSpaceEquiv m ω) * ιₘ (euclideanSpaceEquiv m η))))))) :
    sphereContinuousL2 m S ∈ hardyL2 m :=
  sphereContinuousL2_szegoKernel_mem_hardyL2 hm ω hr S hS

/-- **[BDeS09, §4], p. 8**: `C[f](x) = C[P[f]](x)` for `x ∈ B⁺`, `m ≥ 3`. -/
theorem section_4_szego_reproducing (hm : 3 ≤ m) (f : CliffordSphereL2 m)
    {x : EuclideanPoint m} (hx : euclideanNorm x < 1) :
    cauchyTransform m (sphereCauchyPlus m f) x = cauchyTransform m f x :=
  cauchyTransform_sphereCauchyPlus hm f hx

/-- **[BDeS09, §4], p. 8**: the Hermitean symmetry `S(y, x)‾ = S(x, y)` of the extended Szegő
kernel. -/
theorem section_4_szego_symmetry (x y : EuclideanPoint m) :
    cliffordConj ((euclideanNorm (y - x) ^ m)⁻¹ • (1 + ιₘ y * ιₘ x)) =
      (euclideanNorm (x - y) ^ m)⁻¹ • (1 + ιₘ x * ιₘ y) :=
  cliffordConj_szegoKernel x y

/-- **[BDeS09, §4], p. 8**: `S(x, x) = 1/(1 − |x|²)^{m−1}` for `x ∈ B⁺`. -/
theorem section_4_szego_diagonal (hm : 1 ≤ m) {x : EuclideanPoint m}
    (hx : euclideanNormSq x < 1) :
    ((1 - euclideanNormSq x) ^ m)⁻¹ • (1 + ιₘ x * ιₘ x) =
      algebraMap ℝ (EuclideanCliffordAlgebra m) (1 / (1 - euclideanNormSq x) ^ (m - 1)) :=
  szegoKernel_self hm hx

/-- **[BDeS09, §4 (i)], p. 9**: for `h ∈ H₂⁻(S^{m−1})`, `C[h] = 0` in `B⁺`, `m ≥ 3`. -/
theorem section_4_i (hm : 3 ≤ m) {h : CliffordSphereL2 m} (hh : h ∈ hardyOuterL2 m)
    {x : EuclideanPoint m} (hx : euclideanNorm x < 1) : cauchyTransform m h x = 0 :=
  cauchyTransform_eq_zero_of_mem_hardyOuterL2 hm hh hx

/-- **[BDeS09, §4 (ii)], p. 9**: for `x = rω ∈ B⁻` the Cauchy kernel `C(ζ, x)` belongs to
`H₂⁺(S^{m−1})^⊥ = H₂⁻(S^{m−1})`, `m ≥ 3`. -/
theorem section_4_ii (hm : 3 ≤ m) (ω : unitSphere m) {r : ℝ} (hr : 1 < |r|)
    (S : C(unitSphere m, EuclideanCliffordCoordinates m))
    (hS : ∀ η, S η = euclideanCliffordCoordinateEquiv m (cliffordConj
      ((((sphereMeasure m).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ m)⁻¹ •
        (1 + r • (ιₘ (euclideanSpaceEquiv m ω) * ιₘ (euclideanSpaceEquiv m η))))))) :
    sphereContinuousL2 m S ∈ hardyOuterL2 m :=
  sphereContinuousL2_cauchyKernel_mem_hardyOuterL2 hm ω hr S hS

/-- **[BDeS09, §4 (iii)], p. 9**: `(1/a_m) ∫ (x − ζ)/|x − ζ|ᵐ dS(ζ) = x/|x|ᵐ` for `x ∈ B⁻`,
`m ≥ 2`. -/
theorem section_4_iii (hm : 2 ≤ m) {x : EuclideanPoint m} (hx : 1 < euclideanNorm x) :
    (sphereIntegral fun ζ : unitSphere m =>
      ((sphereMeasure m).real Set.univ * euclideanNorm (x - euclideanSpaceEquiv m ζ) ^ m)⁻¹ •
        ιₘ (x - euclideanSpaceEquiv m ζ)) = (euclideanNorm x ^ m)⁻¹ • ιₘ x :=
  sphereIntegral_sub_div_norm_pow hm hx

/-- **[BDeS09, §4 (iv)], p. 10**: `H₂⁺(S^{m−1})^⊥ = ζ H₂⁺(S^{m−1}) = H₂⁻(S^{m−1})`. -/
theorem section_4_iv :
    (hardyL2 m)ᗮ = (hardyL2 m).map
        ((spherePositionL2 m).toLinearEquiv : CliffordSphereL2 m →ₗ[ℝ] CliffordSphereL2 m) ∧
      (hardyL2 m).map
        ((spherePositionL2 m).toLinearEquiv : CliffordSphereL2 m →ₗ[ℝ] CliffordSphereL2 m) =
        hardyOuterL2 m :=
  orthogonal_hardyL2_eq_map_spherePosition

/-- **[BDeS09, §4 (v)], p. 10**: the Garabedian kernel of the unit sphere,
`L(ζ, x) = ζ S(ζ, x) = (ζ − x)/|ζ − x|ᵐ = E(x − ζ)`. -/
theorem section_4_v {ζ : EuclideanPoint m} (hζ : euclideanNormSq ζ = 1) (x : EuclideanPoint m) :
    ιₘ ζ * ((euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x)) =
      (euclideanNorm (ζ - x) ^ m)⁻¹ • ιₘ (ζ - x) :=
  ι_mul_szegoKernel hζ x

/-- **[BDeS09, §4 (v)], p. 10**: the anti-symmetry `L(y, x) = −L(x, y)` of the extended
Garabedian kernel. -/
theorem section_4_v_antisymm (x y : EuclideanPoint m) :
    (euclideanNorm (y - x) ^ m)⁻¹ • ιₘ (y - x) = -((euclideanNorm (x - y) ^ m)⁻¹ • ιₘ (x - y)) :=
  garabedianKernel_antisymm x y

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
    sphereCauchyMinus m f = spherePositionL2 m (hardyProjection m (spherePositionL2 m f)) :=
  spherePosition_decomposition f

/-- **[BDeS09, §5], p. 12**: `P(x, ζ) = S(ζ, x) − L(ζ, x) x`. -/
theorem section_5_poisson (ζ x : EuclideanPoint m) :
    algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ m) =
      (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) -
        ((euclideanNorm (ζ - x) ^ m)⁻¹ • ιₘ (ζ - x)) * ιₘ x :=
  algebraMap_poisson_eq_szego_sub ζ x

/-- **[BDeS09, §5], p. 12**: `S(ζ, x) + L(ζ, x) x = Q̄(x, ζ)`,
`Q(x, ζ) = (1 − x² + 2xζ)/|ζ − x|ᵐ`. -/
theorem section_5_conj_poisson (ζ x : EuclideanPoint m) :
    (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) +
        ((euclideanNorm (ζ - x) ^ m)⁻¹ • ιₘ (ζ - x)) * ιₘ x =
      cliffordConj ((euclideanNorm (ζ - x) ^ m)⁻¹ •
        (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ ζ))) :=
  szego_add_garabedian_mul ζ x

/-- **[BDeS09, §5], p. 13**: `½ P(x, ζ) + ½ Q̄(x, ζ) = C(ζ, x)`. -/
theorem section_5_cauchy (ζ x : EuclideanPoint m) :
    (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (ζ - x) ^ m) +
      (1 / 2 : ℝ) • cliffordConj ((euclideanNorm (ζ - x) ^ m)⁻¹ •
        (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ ζ))) =
      (euclideanNorm (ζ - x) ^ m)⁻¹ • (1 + ιₘ ζ * ιₘ x) :=
  half_poisson_add_half_conj ζ x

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
        (1 - ιₘ x * ιₘ x + (2 : ℝ) • (ιₘ x * ιₘ ζ))) :=
  exterior_kernels hζ x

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
            sphereL2Clifford f ζ) :=
  harmonicExtension_interior hm f hx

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
            sphereL2Clifford f ζ) :=
  harmonicExtension_exterior hm f hx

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
                ιₘ (euclideanSpaceEquiv m ω)) * sphereL2Clifford f ω) :=
  sphericalMonogenicProjection_succ_ae_eq_neg_mul_half hm k f

/-- **[BDeS09, §6], p. 16**: `P_0[f](ζ) = −(1/a_m) ζ ∫ C_0^{m/2}(t) ζ f(ω) dS(ω)` (`C_{−1} = 0`),
`m ≥ 1`. -/
theorem section_6_projection_P_zero (hm : 1 ≤ m) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inl 0)).starProjection f =ᵐ[sphereMeasure m] fun ζ =>
      cliffordEuclideanCoord m
        (-(((sphereMeasure m).real Set.univ)⁻¹ • ιₘ (euclideanSpaceEquiv m ζ)) *
          sphereIntegral fun ω =>
            ((gegenbauerPolynomial ((m : ℝ) / 2) 0).eval (inner ℝ (ζ : 𝔼) ω) •
                ιₘ (euclideanSpaceEquiv m ζ)) * sphereL2Clifford f ω) :=
  sphericalMonogenicProjection_zero_ae_eq_neg_mul_half hm f

/-- **[BDeS09, §6], p. 16**: the projection onto `M_k⁻ = ζ M_k⁺`,
`Q_k[f](ζ) = −(1/a_m) ∫ {C_k^{m/2}(t) ζ − C_{k−1}^{m/2}(t) ω} ω f(ω) dS(ω)`, at `k + 1`, `m ≥ 2`; the
paper prints a factor `ζ` in front of the integral (`section_6_projection_Q_printed`). -/
theorem section_6_projection_Q (hm : 2 ≤ m) (k : ℕ) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inr (k + 1))).starProjection f =ᵐ[sphereMeasure m] fun ζ =>
      cliffordEuclideanCoord m (-((sphereMeasure m).real Set.univ)⁻¹ • sphereIntegral fun ω =>
        (((gegenbauerPolynomial ((m : ℝ) / 2) (k + 1)).eval (inner ℝ (ζ : 𝔼) ω) •
            ιₘ (euclideanSpaceEquiv m ζ) -
          (gegenbauerPolynomial ((m : ℝ) / 2) k).eval (inner ℝ (ζ : 𝔼) ω) •
            ιₘ (euclideanSpaceEquiv m ω)) * ιₘ (euclideanSpaceEquiv m ω)) * sphereL2Clifford f ω) :=
  sphericalMonogenicPositionProjection_succ_ae_eq_half hm k f

/-- **[BDeS09, §6], p. 16**: `Q_0[f](ζ) = −(1/a_m) ∫ C_0^{m/2}(t) ζ ω f(ω) dS(ω)`, `m ≥ 1`. -/
theorem section_6_projection_Q_zero (hm : 1 ≤ m) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inr 0)).starProjection f =ᵐ[sphereMeasure m] fun ζ =>
      cliffordEuclideanCoord m (-((sphereMeasure m).real Set.univ)⁻¹ • sphereIntegral fun ω =>
        (((gegenbauerPolynomial ((m : ℝ) / 2) 0).eval (inner ℝ (ζ : 𝔼) ω) •
            ιₘ (euclideanSpaceEquiv m ζ)) * ιₘ (euclideanSpaceEquiv m ω)) * sphereL2Clifford f ω) :=
  sphericalMonogenicPositionProjection_zero_ae_eq_half hm f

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
                sphereL2Clifford f ω) :=
  not_forall_sphericalMonogenicPositionProjection_zero_ae_eq_mul_half_printed hm

/-- **[BDeS09, (6.5)], p. 16**: `H[f] = P₀[f] + ∑_{k≥1} P_k[f] − Q_{k−1}[f]`. -/
theorem equation_6_5 (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim (fun k => (sphericalDiracPiece m (.inl k)).starProjection f)
      (fun k => -(sphericalDiracPiece m (.inr k)).starProjection f) i) (sphereHilbert m f) :=
  hasSum_sphereHilbert f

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
      (ballPoissonIntegral (sphereL2Clifford (sphereHilbert m f)) x) :=
  hasSum_ballPoissonIntegral_sum_elim hm f hx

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
        ballPoissonIntegral (sphereL2Clifford (sphereHilbert m f)) ((euclideanNormSq x)⁻¹ • x)) :=
  hasSum_kelvin_ballPoissonIntegral_sum_elim hm f hx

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
            ((euclideanNormSq x)⁻¹ • x)))) :=
  hasSum_half_ballPoissonIntegral_add_sphereHilbert hm f

/-- **[BDeS09, Remark 6.1], p. 19**: the analytic signal `P[f] = ½(f + H[f]) = P_0[f] + ∑ P_k[f]`
and the anti-analytic signal `P^⊥[f] = ½(f − H[f]) = ∑ Q_{k−1}[f]`. -/
theorem remark_6_1_signals (f : CliffordSphereL2 m) :
    hardyProjection m f = (1 / 2 : ℝ) • (f + sphereHilbert m f) ∧
      HasSum (fun k => (sphericalDiracPiece m (.inl k)).starProjection f) (hardyProjection m f) ∧
    hardyOuterProjection m f = (1 / 2 : ℝ) • (f - sphereHilbert m f) ∧
      HasSum (fun k => (sphericalDiracPiece m (.inr k)).starProjection f)
        (hardyOuterProjection m f) :=
  hasSum_hardyProjection_pieces f

/-! ## §7: an alternative Hilbert transform -/

/-- **[BDeS09, Definition 7.1, (7.1)], p. 20**: the interior Hilbert transform
`H⁺[f] = ∑_{k≥1} (k/(m + k − 2)) P_k[f] − Q_{k−1}[f]`, `m ≥ 2`. -/
theorem definition_7_1 (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => ((k : ℝ) / ((m : ℝ) + k - 2)) •
        (sphericalDiracPiece m (.inl k)).starProjection f)
      (fun k : ℕ => -(sphericalDiracPiece m (.inr k)).starProjection f) i)
      (sphereInteriorHilbert m f) :=
  hasSum_sphereInteriorHilbert hm f

/-- **[BDeS09, Proposition 7.2 (i)], p. 20**: `H⁺ : L₂(S^{m−1}) → L₂(S^{m−1})` is a self-adjoint
bounded linear operator, `m ≥ 2`. -/
theorem proposition_7_2_i (hm : 2 ≤ m) :
    (∀ f g : CliffordSphereL2 m, sphereInteriorHilbert m (f + g) =
      sphereInteriorHilbert m f + sphereInteriorHilbert m g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 m), sphereInteriorHilbert m (c • f) =
      c • sphereInteriorHilbert m f) ∧
    (∀ f : CliffordSphereL2 m, ‖sphereInteriorHilbert m f‖ ≤ ‖f‖) ∧
    (∀ f g : CliffordSphereL2 m,
      inner ℝ (sphereInteriorHilbert m f) g = inner ℝ f (sphereInteriorHilbert m g)) :=
  sphereInteriorHilbert_bounded_selfAdjoint hm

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
        {x | euclideanNorm x < 1} :=
  ballPoisson_add_sphereInteriorHilbert_monogenic hm f

/-- **[BDeS09, Proposition 7.2 (iii)], p. 20**: the interior Hilbert transform of a constant
function on `S^{m−1}` is zero, `m ≥ 2`. -/
theorem proposition_7_2_iii (hm : 2 ≤ m) (a : EuclideanCliffordAlgebra m) :
    sphereInteriorHilbert m (sphereRestrictL2 m (CliffordPolynomial.ofClifford a)) = 0 :=
  sphereInteriorHilbert_const hm a

/-- **[BDeS09, Definition 7.3, (7.2)], p. 21**: the exterior Hilbert transform
`H⁻[f] = −P₀[f] + ∑_{k≥1} −P_k[f] + ((m + k − 2)/k) Q_{k−1}[f]`, `m ≥ 2`. -/
theorem definition_7_3 (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => -(sphericalDiracPiece m (.inl k)).starProjection f)
      (fun j : ℕ => (((m : ℝ) + j - 1) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece m (.inr j)).starProjection f) i)
      (sphereExteriorHilbert m f) :=
  hasSum_sphereExteriorHilbert hm f

/-- **[BDeS09, Proposition 7.4 (i)], p. 21**: `H⁻ : L₂(S^{m−1}) → L₂(S^{m−1})` is a self-adjoint
bounded linear operator, `m ≥ 2`. -/
theorem proposition_7_4_i (hm : 2 ≤ m) :
    (∀ f g : CliffordSphereL2 m, sphereExteriorHilbert m (f + g) =
      sphereExteriorHilbert m f + sphereExteriorHilbert m g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 m), sphereExteriorHilbert m (c • f) =
      c • sphereExteriorHilbert m f) ∧
    (∀ f : CliffordSphereL2 m, ‖sphereExteriorHilbert m f‖ ≤ m * ‖f‖) ∧
    (∀ f g : CliffordSphereL2 m,
      inner ℝ (sphereExteriorHilbert m f) g = inner ℝ f (sphereExteriorHilbert m g)) :=
  sphereExteriorHilbert_bounded_selfAdjoint hm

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
      Tendsto (cliffordCoordinates g) (Filter.cocompact _) (𝓝 0) :=
  kelvin_ballPoisson_add_sphereExteriorHilbert_monogenic hm f hg

/-- **[BDeS09, Proposition 7.4 (iii)], p. 21**: the exterior Hilbert transform of the constant
function `1` on `S^{m−1}` is `−1`, `m ≥ 2`. -/
theorem proposition_7_4_iii (hm : 2 ≤ m) :
    sphereExteriorHilbert m (sphereRestrictL2 m (CliffordPolynomial.ofClifford 1)) =
      -sphereRestrictL2 m (CliffordPolynomial.ofClifford 1) :=
  sphereExteriorHilbert_one hm

/-- **[BDeS09, §7], p. 22**: `F^± = f + H^±[f]` belong to `H₂^±(S^{m−1})`, the alternative analytic
signals, `m ≥ 2`. -/
theorem section_7_analytic_signals (hm : 2 ≤ m) (f : CliffordSphereL2 m) :
    f + sphereInteriorHilbert m f ∈ hardyL2 m ∧ f + sphereExteriorHilbert m f ∈ hardyOuterL2 m :=
  add_sphereInteriorHilbert_mem hm f

end CliffordAnalysis.BDeS09
