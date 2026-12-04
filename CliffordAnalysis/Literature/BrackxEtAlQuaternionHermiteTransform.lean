/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.QuaternionHermiteBenchmark
public import CliffordAnalysis.Spherical.QuaternionHermiteParseval
public import CliffordAnalysis.Spherical.QuaternionHermiteTransform
public import ClassicalAnalysis.HermiteTransform.HermiteTransform
public import ClassicalAnalysis.Fourier.WaveletAdmissibility

/-!
# [BDeSSqh]: The Hermite transform in quaternionic analysis

F. Brackx, N. De Schepper and F. Sommen, "The Hermite transform in quaternionic analysis," Ghent
University preprint (undated, the authors at `cage.rug.ac.be`, the companion of [BDeSS03]); read in
the authors' LaTeX source and its 17-page PDF, whose pages the docstrings give.  §1, pp. 1–2:
introduction.  §2, pp. 2–3: Martens' one-dimensional Hermite transform: window, (1), the orthonormal
`G_n^σ`, (2), the coefficients, the filter functions, the pattern functions.  §3, pp. 4–5:
quaternionic analysis in `ℝ³`: the units, the conjugation, the embedding of `ℝ³` in `ℍ^{(p)}`, the
product (3), the scalar and vector products, `x² = −|x|²`, `x⁻¹`, `∂² = −Δ`, the Riesz system, the
Fourier transform.  §4.1, p. 6: the `ℍ`-Hermite polynomials, Rodrigues' formula, `H₀, …, H₄`, the
parity, the recurrence and the orthogonality relation (4) with `γ_{2p}`, `γ_{2p+1}`.  §4.2, pp. 7–8:
the `ℍ`-Hermite transform, (5), the scaled orthogonality, `K_n^σ`, (6), the coefficients, the
decomposition of the complete signal and the pattern functions, the filter functions and their
Fourier transforms.  §4.3, p. 9: a pure quaternion-valued signal.  §5.1, p. 10: the one-dimensional
CWT and admissibility.  §5.2, pp. 10–11: the `ℍ`-Hermite wavelets.  §5.3, pp. 11–13: the `ℍ`-Hermite
CWT (7), the Parseval formula, the admissibility constant and the reconstruction (8).  §6, p. 14:
`σ = √2μ`, (9), (10).  §7, pp. 15–17: four benchmark signals for `D_1^σ`.  The equations are
numbered as the source's labelled displays, in order.

The setting.  `ℍ` is mathlib's `Quaternion ℝ` with `e₁, e₂, e₁₂ = i, j, k` (`pureQuaternionUnit`);
`x ∈ ℝ³` is `EuclideanPoint 3` and the pure quaternion `x e₁ + y e₂ + z e₁₂` is `pureQuaternion x`;
the complex quaternions are `Quaternion ℂ` with the paper's conjugation `quaternionConjC`
(`ī = −i`) and the real ones in them by `quaternionToComplex`; `∂` is `spaceQuaternionDirac`, the
partial derivatives `spaceQuaternionPartial`.  Every object is the image of the Clifford object of
[BDeSS03] in `ℝ³` under the algebra map `φ : Cl_{0,3} → ℍ`, `eⱼ ↦ i, j, k`
(`quaternionCornerHom`), which intertwines the conjugations, the integrals and the Dirac
operators: `H_n` is `quaternionHermite n`, `γ_n` is `cliffordHermiteTransformConst 3 n 0`,
`V^σ, W^σ` are `cliffordHermiteWindow`, `cliffordHermiteWeight`, `K_n^σ, L_n^σ(p), D_n^σ, Q_n^σ`
are `quaternionHermiteFunction`, `quaternionHermiteCoeff`, `quaternionHermiteFilter`,
`quaternionHermitePattern`, `B_N` is `quaternionHermiteOddPoly N`, `ψ_n, ψ_n^{a,b}, F_n(a, b)` are
`quaternionHermiteWavelet`, `quaternionHermiteWaveletFamily`, `quaternionHermiteCWT`, `C_n` is
`cliffordHermiteAdmissibility 3 n`, `[F_n, G_n]` is `quaternionHermiteCWTInner`; `F̂` is
`quaternionFourier`.  §2 is the library's one-dimensional Hermite transform of [BDeSS03, §2].  §7: as
in [BDeSS03, §9], `γ_1` is a parameter `γ`.

Where the formal statement departs from the paper:

* §2 is read as in [BDeSS03, §2]: (2) in `L²(ℝ)` for `Ṽ^σ(· − kT) L ∈ L²`, the pattern expansion
  in `L²` (both orders of summation);
* the signals of §4 are `ℍ`-valued functions with `L(x)` on the left of the products, as printed;
  "under very general conditions" (6) is refuted as printed and kept in its corrected forms (the
  coefficients of a finite expansion; (6) at every grid point gives (10)); the sampling grid `P` is
  any set of points with the weight summable and nonzero;
* the Riesz system is stated for `F = f e₁ + g e₂ + h e₁₂` with `f, g, h` differentiable on the open
  set, `div` and `curl` through the coordinate partial derivatives (`smoothScalarPartial`);
  `∂² = −Δ` for `C²` functions;
* "polynomial of degree `k` in the variable `x`" is `H_k(x) = (hermiteRadial 3 k)(x)` with
  `natDegree = k`; even and odd powers are the vanishing coefficients; `B_N(√2|x|/σ)` is `B_N` at
  `|√2x/σ|²`;
* §4.3: the split of `L_{2N+1}^σ(p)` into the scalar and the pure quaternion integral is stated for
  `L(·) D_{2N+1}^σ(p − ·)` integrable; "no contributions in the direction orthogonal to (resp. of)
  the signal" as `⟨L, w⟩ = ⟨L, w_∥⟩` and `L × w = L × w_⊥`;
* §5.1: the admissibility condition is integrability of `|ĝ|²/|ξ|`; "oscillating" is read as
  taking positive and negative values on sets of positive measure (for a real `g`), "decays to zero
  at infinity" as `∫_{|x|>R} |g| → 0` (true of every `g ∈ L¹`; pointwise decay does not follow);
* §5.2–5.3: the `L²` statements (the Fourier forms of `F_n(a, b)`, Parseval, the isometry, the
  non-surjectivity, (8)) are proved for `ℍ`-valued Schwartz signals, with the full quaternion
  product; integrals of `ℍ[ℂ]`-valued functions are taken in coordinates; `|ξ|^{2n−3}` is a `zpow`;
  `SO(3)`-invariance is invariance under every linear isometry; `A₂` is the area of `S²`;
  non-surjectivity is read on the Schwartz domain;
* §6: `L_n^{√2μ}(p) = μ^{−3/2}γ_n^{−1} \overline{F_n(μ, p)}` for `F = L̄`;
* the delta signals of §7 are the line, plane and half-line integrals of `D_1^σ(p − ·)`, the limits
  are read along filters uniform in the remaining coordinates, "perpendicular to the `x`-axis" as
  the difference from the infinite rod's coefficient tending to `0`, the extrema on the axis as those
  of the `e₁`-component.

Printed forms refuted (`_printed`): (6) "under very general conditions" and the decomposition of the
complete signal (10) (both as in [BDeSS03]); (9) with `exp(−|x − p|/(2μ²))`, the norm not squared;
and §7's "maximum value for `p₁ = 1` and minimum value for `p₁ = −1`" (as in [BDeSS03]).

This file is [BDeSSqh]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSSqh

open Real MeasureTheory

/-! ## §2: the classical Hermite transform -/

section

open Real Polynomial MeasureTheory ClassicalAnalysis

/-- **[BDeSSqh, §2]**, p. 3: the polynomials `G_n^σ` are orthonormal with respect to
`(Ṽ^σ(x))²`: `∫ (Ṽ^σ(x))² G_m^σ(x) G_n^σ(x) dx = δ_{m,n}`. -/
theorem section_2_orthonormal (σ : ℝ) (hσ : 0 < σ) (m n : ℕ) :
    ∫ x, hermiteWindow σ x ^ 2 * hermiteTransformPoly σ m x * hermiteTransformPoly σ n x =
      if m = n then 1 else 0 :=
  integral_hermiteWindow_sq_mul_hermiteTransformPoly hσ m n

/-- **[BDeSSqh, §2]**, p. 3: "these uniquely determined polynomials" — polynomials of degree
`n` with positive leading coefficient, orthonormal for `(Ṽ^σ)²`, are `G_n^σ = (2ⁿ n!)^{−1/2} Hₙ(x/σ)`. -/
theorem section_2_unique (σ : ℝ) (hσ : 0 < σ) (p : ℕ → ℝ[X])
    (hp : ∀ n, (p n).natDegree = n) (hpl : ∀ n, 0 < (p n).leadingCoeff)
    (hpo : ∀ m n, ∫ x, hermiteWindow σ x ^ 2 * (p m).eval x * (p n).eval x =
      if m = n then 1 else 0) (n : ℕ) (x : ℝ) :
    (p n).eval x = hermiteTransformPoly σ n x :=
  eval_eq_hermiteTransformPoly_of_orthonormal hσ hp hpl hpo n x

/-- **[BDeSSqh, §2]**, p. 3: the weight function `W̃^σ(x) = ∑_k Ṽ^σ(x − kT)` converges. -/
theorem section_2_weight_summable (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    Summable fun k : ℤ => hermiteWindow σ (x - k * T) :=
  summable_hermiteWindow_sub hσ hT x

/-- **[BDeSSqh, §2]**, p. 3: "The function `W̃^σ(x)`, the so-called weight function, is positive
for all `x`." -/
theorem section_2_weight_pos (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    0 < hermiteWeight σ T x :=
  hermiteWeight_pos hσ hT x

/-- **[BDeSSqh, §2, (1)]**, p. 2:
`L(x) = (W̃^σ(x))⁻¹ ∑_{k=−∞}^{+∞} L(x) Ṽ^σ(x − kT)`. -/
theorem equation_1 (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (x : ℝ) :
    L x = (hermiteWeight σ T x)⁻¹ * ∑' k : ℤ, L x * hermiteWindow σ (x - k * T) :=
  eq_hermiteWeight_inv_mul_tsum hσ hT L x

/-- **[BDeSSqh, §2, (2)]**, p. 3: `Ṽ^σ(x − kT) L(x) = ∑_{n=0}^∞ L_n^σ(kT) K_n^σ(x − kT)`, read in
`L²(ℝ)` for `Ṽ^σ(· − kT) L ∈ L²(ℝ)` ("under very general conditions"). -/
theorem equation_2 (σ T : ℝ) (hσ : 0 < σ) (L : ℝ → ℝ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) • hermiteTransformLp σ n (k * T))
      (hL.toLp _) :=
  hasSum_hermiteCoefficient_smul_hermiteTransformLp hσ hL

/-- **[BDeSSqh, §2, (2)]**, p. 3: the `K_n^σ(· − a)`, `K_n^σ = Ṽ^σ G_n^σ`, are an orthonormal
basis of `L²(ℝ)` (the "orthogonal functions" of the decomposition). -/
theorem section_2_basis (σ : ℝ) (hσ : 0 < σ) (a : ℝ) :
    ⇑(hermiteTransformBasis hσ a) = fun n => hermiteTransformLp σ n a :=
  coe_hermiteTransformBasis hσ a

/-- **[BDeSSqh, §2]**, p. 3: the Hermite coefficient
`L_n^σ(kT) = ∫ L(x) G_n^σ(x − kT) (Ṽ^σ(x − kT))² dx` is the coefficient of (2). -/
theorem section_2_coefficient (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    hermiteCoefficient σ L n (k * T) = inner ℝ (hermiteTransformLp σ n (k * T)) (hL.toLp _) :=
  hermiteCoefficient_eq_inner σ n hL

/-- **[BDeSSqh, §2]**, p. 3: `L_n^σ(kT)` is the convolution of `L` with `D_n^σ`, sampled at `kT`. -/
theorem section_2_convolution (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    hermiteCoefficient σ L n (k * T) =
      convolution L (hermiteFilter σ n) (ContinuousLinearMap.mul ℝ ℝ) volume (k * T) :=
  hermiteCoefficient_eq_convolution σ L n (k * T)

/-- **[BDeSSqh, §2]**, p. 3: `D_n^σ(x) = σⁿ/√(2ⁿ n!) dⁿ/dxⁿ (1/(σ√π) exp(−x²/σ²))`. -/
theorem section_2_filter_derivative (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) *
      iteratedDeriv n (fun y => 1 / (σ * √π) * rexp (-y ^ 2 / σ ^ 2)) x :=
  hermiteFilter_eq_iteratedDeriv hσ n x

/-- **[BDeSSqh, §2]**, p. 3: the expansion into pattern functions
`L(x) = ∑_{n=0}^∞ ∑_{k=−∞}^{+∞} L_n^σ(kT) Q_n^σ(x − kT)`, `Q_n^σ = K_n^σ / W̃^σ`, in the paper's
order, read in `L²(ℝ)` for `L ∈ L²(ℝ)` with `∑_k ‖Ṽ^σ(· − kT) L‖_{L²} < ∞`. -/
theorem section_2_pattern (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume)
    (hs : Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)) :
    HasSum (fun n => ∑' k : ℤ,
        hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      (hL.toLp L) :=
  hasSum_tsum_hermiteCoefficient_smul_hermitePattern hσ hT hL hs

/-- **[BDeSSqh, §2]**, p. 3: the pattern-function expansion for every `L ∈ L²(ℝ)`, in the order
in which it comes from (1) and (2): within the window `k`,
`Ṽ^σ(x − kT) L(x) / W̃^σ(x) = ∑ₙ L_n^σ(kT) Q_n^σ(x − kT)`. -/
theorem section_2_pattern_window (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) (k : ℤ) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) •
        (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      ((memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _) :=
  hasSum_hermiteCoefficient_smul_hermitePattern hσ hT hL k

/-- **[BDeSSqh, §2]**, p. 3: … and the windows reassemble `L`:
`∑_k Ṽ^σ(x − kT) L(x) / W̃^σ(x) = L(x)` in `L²(ℝ)`. -/
theorem section_2_pattern_windows (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) :
    HasSum (fun k : ℤ =>
        (memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _)
      (hL.toLp L) :=
  hasSum_hermiteWindow_mul_div_hermiteWeight hσ hT hL

end

/-! ## §3: quaternionic analysis -/

section

open Matrix ClassicalAnalysis

/-- **[BDeSSqh, §3]**, p. 4: `e₁² = e₂² = e₁₂² = −1`, `e₁e₂ = e₁₂ = −e₂e₁`, `e₂e₁₂ = e₁ = −e₁₂e₂`,
`e₁₂e₁ = e₂ = −e₁e₁₂`. -/
theorem section_3_relations :
    pureQuaternionUnit 0 * pureQuaternionUnit 0 = -1 ∧ pureQuaternionUnit 1 * pureQuaternionUnit 1 = -1 ∧
      pureQuaternionUnit 2 * pureQuaternionUnit 2 = -1 ∧
      pureQuaternionUnit 0 * pureQuaternionUnit 1 = pureQuaternionUnit 2 ∧
      pureQuaternionUnit 2 = -(pureQuaternionUnit 1 * pureQuaternionUnit 0) ∧
      pureQuaternionUnit 1 * pureQuaternionUnit 2 = pureQuaternionUnit 0 ∧
      pureQuaternionUnit 0 = -(pureQuaternionUnit 2 * pureQuaternionUnit 1) ∧
      pureQuaternionUnit 2 * pureQuaternionUnit 0 = pureQuaternionUnit 1 ∧
      pureQuaternionUnit 1 = -(pureQuaternionUnit 0 * pureQuaternionUnit 2) :=
  pureQuaternionUnit_mul_table

/-- **[BDeSSqh, §3]**, p. 4: `ē₁ = −e₁`, `ē₂ = −e₂`, `ē₁₂ = −e₁₂`. -/
theorem section_3_conjugation (j : Fin 3) : star (pureQuaternionUnit j) = -pureQuaternionUnit j :=
  star_pureQuaternionUnit j

/-- **[BDeSSqh, §3]**, p. 4: the complex coefficients are conjugated too, `ī = −i`. -/
theorem section_3_conjugation_I : quaternionConjC (Complex.I • 1) = -(Complex.I • 1) :=
  quaternionConjC_I_smul_one

/-- **[BDeSSqh, §3]**, p. 4: `x = x e₁ + y e₂ + z e₁₂`. -/
theorem section_3_embedding (x : EuclideanPoint 3) :
    pureQuaternion x = x 0 • pureQuaternionUnit 0 + x 1 • pureQuaternionUnit 1 + x 2 • pureQuaternionUnit 2 :=
  pureQuaternion_eq_sum x

/-- **[BDeSSqh, (3)]**, p. 4: `x x' = −xx' − yy' − zz' + (yz' − y'z)e₁ + (x'z − xz')e₂
+ (xy' − x'y)e₁₂`. -/
theorem equation_3 (x x' : EuclideanPoint 3) :
    pureQuaternion x * pureQuaternion x' =
      ⟨-(x 0 * x' 0) - x 1 * x' 1 - x 2 * x' 2, x 1 * x' 2 - x' 1 * x 2, x' 0 * x 2 - x 0 * x' 2,
        x 0 * x' 1 - x' 0 * x 1⟩ :=
  pureQuaternion_mul_pureQuaternion x x'

/-- **[BDeSSqh, §3]**, p. 4: `⟨x, x'⟩ = Re(x̄ x') = xx' + yy' + zz'`. -/
theorem section_3_scalar_product (x x' : EuclideanPoint 3) :
    (star (pureQuaternion x) * pureQuaternion x').re = x ⬝ᵥ x' :=
  re_star_pureQuaternion_mul x x'

/-- **[BDeSSqh, §3]**, p. 4: `x x' = −⟨x, x'⟩ + x × x'`. -/
theorem section_3_product_cross (x x' : EuclideanPoint 3) :
    pureQuaternion x * pureQuaternion x' =
      -((x ⬝ᵥ x' : ℝ) : Quaternion ℝ) + pureQuaternion (crossProduct x x') :=
  pureQuaternion_mul_eq_cross x x'

/-- **[BDeSSqh, §3]**, p. 4: `x² = −x̄ x = −⟨x, x⟩ = −|x|²`. -/
theorem section_3_square (x : EuclideanPoint 3) :
    pureQuaternion x ^ 2 = -(star (pureQuaternion x) * pureQuaternion x) ∧
      pureQuaternion x ^ 2 = -((x ⬝ᵥ x : ℝ) : Quaternion ℝ) ∧
      pureQuaternion x ^ 2 = -((euclideanNormSq x : ℝ) : Quaternion ℝ) :=
  pureQuaternion_sq x

/-- **[BDeSSqh, §3]**, p. 5: each non-zero pure quaternion has the inverse `x⁻¹ = x̄/|x|²`. -/
theorem section_3_inverse {x : EuclideanPoint 3} (hx : x ≠ 0) :
    (pureQuaternion x)⁻¹ = (euclideanNormSq x)⁻¹ • star (pureQuaternion x) :=
  pureQuaternion_inv hx

/-- **[BDeSSqh, §3]**, p. 5: `∂ = ∂_x e₁ + ∂_y e₂ + ∂_z e₁₂` splits the Laplacian,
`∂² = −(∂_x² + ∂_y² + ∂_z²)`, on `C²` functions. -/
theorem section_3_dirac_sq {F : EuclideanPoint 3 → Quaternion ℝ} (hF : ContDiff ℝ 2 F)
    (x : EuclideanPoint 3) :
    spaceQuaternionDirac (spaceQuaternionDirac F) x =
      -∑ j, spaceQuaternionPartial j (spaceQuaternionPartial j F) x :=
  spaceQuaternionDirac_spaceQuaternionDirac hF x

/-- **[BDeSSqh, §3]**, p. 5: left monogenicity of `F = f e₁ + g e₂ + h e₁₂` in the open set `Ω` is
equivalent with the Riesz system `div F⃗ = 0`, `curl F⃗ = 0` in `Ω`. -/
theorem section_3_riesz {f g h : EuclideanPoint 3 → ℝ} {Ω : Set (EuclideanPoint 3)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω) (hg : DifferentiableOn ℝ g Ω)
    (hh : DifferentiableOn ℝ h Ω) :
    (∀ x ∈ Ω, spaceQuaternionDirac
        (fun y => f y • pureQuaternionUnit 0 + g y • pureQuaternionUnit 1 + h y • pureQuaternionUnit 2) x = 0) ↔
      ∀ x ∈ Ω, smoothScalarPartial 0 f x + smoothScalarPartial 1 g x + smoothScalarPartial 2 h x = 0 ∧
        (smoothScalarPartial 1 h x - smoothScalarPartial 2 g x = 0 ∧
          smoothScalarPartial 2 f x - smoothScalarPartial 0 h x = 0 ∧
          smoothScalarPartial 0 g x - smoothScalarPartial 1 f x = 0) :=
  spaceQuaternionDirac_eqOn_zero_iff_riesz hΩ hf hg hh

/-- **[BDeSSqh, §3]**, p. 5: the Fourier transform `F̂(u) = ∫ exp(−i⟨x, u⟩) F(x) dV(x)`. -/
theorem section_3_fourier (F : EuclideanPoint 3 → Quaternion ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier F u = quaternionOfCoordC (∫ x : EuclideanSpace ℝ (Fin 3),
      Complex.exp (-(Complex.I * (inner ℝ x u : ℝ))) • quaternionCoordC (F (WithLp.ofLp x))) :=
  rfl

end

/-! ## §4.1: the `ℍ`-Hermite polynomials -/

section

/-- **[BDeSSqh, §4.1]**, p. 6: `H_n(x) = (−1)ⁿ exp(|x|²/2) ∂ⁿ exp(−|x|²/2)`. -/
theorem section_4_1_rodrigues (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite n x =
      ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
        spaceQuaternionDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : Quaternion ℝ)) x :=
  quaternionHermite_eq_rodrigues n x

/-- **[BDeSSqh, §4.1]**, p. 6: `H₀ = 1`, `H₁ = x`, `H₂ = x² + 3 = −r² + 3`, `H₃ = x³ + 5x`,
`H₄ = x⁴ + 10x² + 15 = r⁴ − 10r² + 15`, `r = |x|`. -/
theorem section_4_1_first (x : EuclideanPoint 3) :
    quaternionHermite 0 x = 1 ∧ quaternionHermite 1 x = pureQuaternion x ∧
      quaternionHermite 2 x = pureQuaternion x ^ 2 + 3 ∧
      quaternionHermite 2 x = ((-euclideanNormSq x + 3 : ℝ) : Quaternion ℝ) ∧
      quaternionHermite 3 x = pureQuaternion x ^ 3 + 5 * pureQuaternion x ∧
      quaternionHermite 4 x = pureQuaternion x ^ 4 + 10 * pureQuaternion x ^ 2 + 15 ∧
      quaternionHermite 4 x = ((euclideanNormSq x ^ 2 - 10 * euclideanNormSq x + 15 : ℝ) : Quaternion ℝ) :=
  quaternionHermite_le_four x

/-- **[BDeSSqh, §4.1]**, p. 6: `H₃(x) = (−r³ + 5r) ω`, `x = r ω`, `ω = x/r`. -/
theorem section_4_1_third_polar {x : EuclideanPoint 3} (hx : x ≠ 0) :
    quaternionHermite 3 x =
      (-√(euclideanNormSq x) ^ 3 + 5 * √(euclideanNormSq x)) •
        ((√(euclideanNormSq x))⁻¹ • pureQuaternion x) :=
  quaternionHermite_three_eq_polar hx

/-- **[BDeSSqh, §4.1]**, p. 6: the spherical co-ordinates `x = r ω`, `r = |x|`,
`ω = sin θ cos φ e₁ + sin θ sin φ e₂ + cos θ e₁₂`, `θ ∈ [0, π]`, `φ ∈ [0, 2π]`. -/
theorem section_4_1_spherical (x : EuclideanPoint 3) :
    ∃ r θ φ : ℝ, r = √(euclideanNormSq x) ∧ θ ∈ Set.Icc 0 π ∧ φ ∈ Set.Icc 0 (2 * π) ∧
      pureQuaternion x = r • (Real.sin θ * Real.cos φ) • pureQuaternionUnit 0 +
        r • (Real.sin θ * Real.sin φ) • pureQuaternionUnit 1 + r • Real.cos θ • pureQuaternionUnit 2 :=
  exists_sphericalCoordinates x

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_k(x)` is a polynomial of degree `k` in the variable `x`". -/
theorem section_4_1_degree (k : ℕ) (x : EuclideanPoint 3) :
    (hermiteRadial 3 k).natDegree = k ∧ quaternionHermite k x = Polynomial.aeval (pureQuaternion x) (hermiteRadial 3 k) :=
  ⟨natDegree_hermiteRadial_three k, rfl⟩

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_{2k}(x)` only contains even powers, while `H_{2k+1}(x)` only
contains odd ones". -/
theorem section_4_1_parity {n j : ℕ} (hj : j % 2 ≠ n % 2) : (hermiteRadial 3 n).coeff j = 0 :=
  coeff_hermiteRadial_three_eq_zero hj

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_{2k}(x)` is real valued". -/
theorem section_4_1_real {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    quaternionHermite n x = ((hermiteRadialProfile 3 n (euclideanNormSq x) : ℝ) : Quaternion ℝ) :=
  quaternionHermite_eq_coe_of_even hn x

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_{2k+1}(x)` is `ℍ^{(p)}`-valued". -/
theorem section_4_1_pure {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    quaternionHermite n x = hermiteRadialProfile 3 n (euclideanNormSq x) • pureQuaternion x ∧
      (quaternionHermite n x).re = 0 :=
  quaternionHermite_eq_smul_of_odd hn x

/-- **[BDeSSqh, §4.1]**, p. 6: the recurrence relation `H_{n+1}(x) = (x − ∂) H_n(x)`. -/
theorem section_4_1_recurrence (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite (n + 1) x =
      pureQuaternion x * quaternionHermite n x - spaceQuaternionDirac (quaternionHermite n) x :=
  quaternionHermite_succ n x

/-- **[BDeSSqh, (4)]**, p. 6: `∫ exp(−|x|²/2) H̄_k(x) H_l(x) dV(x) = γ_k δ_{k,l}`. -/
theorem equation_4 (k l : ℕ) :
    ∫ x : EuclideanPoint 3, Real.exp (-euclideanNormSq x / 2) •
        (star (quaternionHermite k x) * quaternionHermite l x) =
      if k = l then ((cliffordHermiteTransformConst 3 k 0 : ℝ) : Quaternion ℝ) else 0 :=
  integral_exp_smul_star_quaternionHermite_mul k l

/-- **[BDeSSqh, §4.1]**, p. 6: `γ_{2p} = 2^{2p+3/2} p! π^{3/2} Γ(3/2 + p)/Γ(3/2)`. -/
theorem section_4_1_gamma_even (p : ℕ) :
    cliffordHermiteTransformConst 3 (2 * p) 0 =
      2 ^ (2 * (p : ℝ) + 3 / 2) * p.factorial * π ^ ((3 : ℝ) / 2) *
        Real.Gamma (3 / 2 + p) / Real.Gamma (3 / 2) :=
  cliffordHermiteTransformConst_three_two_mul p

/-- **[BDeSSqh, §4.1]**, p. 6: `γ_{2p+1} = 2^{2p+3/2+1} p! π^{3/2} Γ(3/2 + p + 1)/Γ(3/2)`. -/
theorem section_4_1_gamma_odd (p : ℕ) :
    cliffordHermiteTransformConst 3 (2 * p + 1) 0 =
      2 ^ (2 * (p : ℝ) + 3 / 2 + 1) * p.factorial * π ^ ((3 : ℝ) / 2) *
        Real.Gamma (3 / 2 + p + 1) / Real.Gamma (3 / 2) :=
  cliffordHermiteTransformConst_three_two_mul_add_one p

end

/-! ## §4.2: the `ℍ`-Hermite transform -/

section

open ClassicalAnalysis

/-- **[BDeSSqh, §4.2]**, p. 7: the window `V^σ(x) = exp(−|x|²/(2σ²)) = exp(−(x² + y² + z²)/(2σ²))`. -/
theorem section_4_2_window (σ : ℝ) (x : EuclideanPoint 3) :
    cliffordHermiteWindow σ x = Real.exp (-euclideanNormSq x / (2 * σ ^ 2)) ∧
      euclideanNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  ⟨rfl, Fin.sum_univ_three _⟩

/-- **[BDeSSqh, (5)]**, p. 7: `L(x) = W^σ(x)⁻¹ ∑_{p ∈ P} L(x) V^σ(x − p)` for an `ℍ`-valued signal. -/
theorem equation_5 {σ : ℝ} {P : Set (EuclideanPoint 3)} (L : EuclideanPoint 3 → Quaternion ℝ)
    {x : EuclideanPoint 3} (hW : cliffordHermiteWeight σ P x ≠ 0) :
    L x = (cliffordHermiteWeight σ P x)⁻¹ •
      ∑' p : P, cliffordHermiteWindow σ (x - (p : EuclideanPoint 3)) • L x :=
  eq_cliffordHermiteWeight_inv_smul_tsum L hW

/-- **[BDeSSqh, §4.2]**, p. 7: "the positive scalar-valued weight function" `W^σ`. -/
theorem section_4_2_weight_pos {σ : ℝ} {P : Set (EuclideanPoint 3)} (hP : P.Nonempty)
    {x : EuclideanPoint 3}
    (hs : Summable fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint 3))) :
    0 < cliffordHermiteWeight σ P x :=
  cliffordHermiteWeight_pos hP hs

/-- **[BDeSSqh, §4.2]**, p. 7: `∫ H̄_n(√2x/σ) H_{n'}(√2x/σ) (V^σ(x))² dV(x) = σ³/2^{3/2} γ_n δ_{n,n'}`. -/
theorem section_4_2_orthogonality {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    ∫ x : EuclideanPoint 3, cliffordHermiteWindow σ x ^ 2 •
        (star (quaternionHermite n ((√2 / σ) • x)) * quaternionHermite n' ((√2 / σ) • x)) =
      if n = n' then
        ((σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0 : ℝ) : Quaternion ℝ)
      else 0 :=
  integral_window_sq_smul_star_quaternionHermite_mul hσ n n'

/-- **[BDeSSqh, §4.2]**, p. 7: the `K_n^σ = V^σ H_n(√2 ·/σ)` are scalar valued for even `n`. -/
theorem section_4_2_function_even (σ : ℝ) {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    ∃ r : ℝ, quaternionHermiteFunction σ n x = r :=
  quaternionHermiteFunction_eq_coe_of_even σ hn x

/-- **[BDeSSqh, §4.2]**, p. 7: the `K_n^σ` are `ℍ^{(p)}`-valued for odd `n`. -/
theorem section_4_2_function_odd (σ : ℝ) {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    (quaternionHermiteFunction σ n x).re = 0 :=
  re_quaternionHermiteFunction_of_odd σ hn x

/-- **[BDeSSqh, §4.2]**, p. 7: `∫ K̄_n^σ(x) K_{n'}^σ(x) dV(x) = σ³/2^{3/2} γ_n δ_{n,n'}`. -/
theorem section_4_2_function_orthogonality {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    ∫ x : EuclideanPoint 3, star (quaternionHermiteFunction σ n x) * quaternionHermiteFunction σ n' x =
      if n = n' then
        ((σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0 : ℝ) : Quaternion ℝ)
      else 0 :=
  integral_star_quaternionHermiteFunction_mul hσ n n'

/-- **[BDeSSqh, §4.2, (6)]**, p. 7, as printed — refuted: "under very general conditions"
`V^σ(x − p) L(x) = ∑_j L_j^σ(p) K̄_j^σ(x − p)` fails already for real Schwartz signals
(witness `x y e^{−|x|²/2}`, `p = 0`). -/
theorem equation_6_printed (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint 3 → Quaternion ℝ,
      (∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ,
        ∀ x, L x = (f ((euclideanSpaceEquiv 3).symm x) : Quaternion ℝ)) →
      ∀ p x : EuclideanPoint 3,
        cliffordHermiteWindow σ (x - p) • L x =
          ∑' j, quaternionHermiteCoeff σ L j p * star (quaternionHermiteFunction σ j (x - p)) :=
  not_forall_quaternionHermiteLocalizedExpansion_printed σ

/-- **[BDeSSqh, §4.2, (6)]**, p. 8, corrected ("Here we have put"): the coefficients of a finite
expansion `V^σ(x − p) L(x) = ∑_{j ∈ I} a_j K̄_j^σ(x − p)` of the localized `ℍ`-valued signal are the
`L_j^σ(p)`. -/
theorem equation_6_coefficients {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint 3 → Quaternion ℝ}
    {p : EuclideanPoint 3} (I : Finset ℕ) (a : ℕ → Quaternion ℝ)
    (h : ∀ x, cliffordHermiteWindow σ (x - p) • L x =
      ∑ j ∈ I, a j * star (quaternionHermiteFunction σ j (x - p)))
    {n : ℕ} (hn : n ∈ I) :
    a n = quaternionHermiteCoeff σ L n p :=
  eq_quaternionHermiteCoeff_of_eq_sum hσ I a h hn

/-- **[BDeSSqh, §4.2]**, p. 8: `L_n^σ(p) = 2^{3/2}/(σ³γ_n) ∫ L(x) H_n(√2(x − p)/σ) (V^σ(x − p))² dV(x)
= 2^{3/2}/(σ³γ_n) ∫ L(x) K_n^σ(x − p) V^σ(x − p) dV(x)`. -/
theorem section_4_2_coefficients (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p =
      (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ x, cliffordHermiteWindow σ (x - p) • (L x * quaternionHermiteFunction σ n (x - p)) :=
  quaternionHermiteCoeff_eq_function σ L n p

/-- **[BDeSSqh, §4.2 and (10)]**, pp. 8, 14, as printed — refuted on every lattice `Tℤ³`:
`L(x) = ∑_j ∑_{p ∈ P} L_j^σ(p) Q_j^σ(x − p)` fails for `sin(2πx/T) sin(2πy/T)`. -/
theorem equation_10_printed {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint 3 → Quaternion ℝ, ∀ x : EuclideanPoint 3,
      L x = ∑' j, ∑' p : cliffordHermiteLattice (m := 3) T,
        quaternionHermiteCoeff σ L j p *
          quaternionHermitePattern σ (cliffordHermiteLattice T) j (x - (p : EuclideanPoint 3)) :=
  not_forall_quaternionHermitePatternExpansion_printed hT σ

/-- **[BDeSSqh, §4.2 and (10)]**, corrected: "combining (5) and (6)", wherever (6) holds at every
grid point and the weight is periodic, the decomposition of the complete signal holds. -/
theorem equation_10 {σ : ℝ} {P : Set (EuclideanPoint 3)}
    {L : EuclideanPoint 3 → Quaternion ℝ} {x : EuclideanPoint 3}
    (h6 : ∀ p ∈ P, HasSum (fun j => quaternionHermiteCoeff σ L j p *
        star (quaternionHermiteFunction σ j (x - p))) (cliffordHermiteWindow σ (x - p) • L x))
    (hW : HasSum (fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint 3)))
      (cliffordHermiteWeight σ P x))
    (hW0 : cliffordHermiteWeight σ P x ≠ 0)
    (hper : ∀ p ∈ P, cliffordHermiteWeight σ P (x - p) = cliffordHermiteWeight σ P x) :
    HasSum (fun p : P => ∑' j, quaternionHermiteCoeff σ L j p *
        quaternionHermitePattern σ P j (x - (p : EuclideanPoint 3))) (L x) :=
  hasSum_quaternionHermiteCoeff_mul_pattern h6 hW hW0 hper

/-- **[BDeSSqh, §4.2]**, p. 8: `Q_j^σ(x) = K̄_j^σ(x)/W^σ(x) = H̄_j(√2x/σ) V^σ(x)/W^σ(x)`. -/
theorem section_4_2_pattern (σ : ℝ) (P : Set (EuclideanPoint 3)) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermitePattern σ P n x =
      (cliffordHermiteWindow σ x / cliffordHermiteWeight σ P x) • star (quaternionHermite n ((√2 / σ) • x)) :=
  quaternionHermitePattern_eq σ P n x

/-- **[BDeSSqh, §4.2]**, p. 8: the coefficients are the convolution of the signal with the filter
functions, `L_n^σ(p) = ∫ L(x) D_n^σ(p − x) dV(x)`. -/
theorem section_4_2_convolution (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p = ∫ x, L x * quaternionHermiteFilter σ n (p - x) :=
  quaternionHermiteCoeff_eq_integral_filter σ L n p

/-- **[BDeSSqh, §4.2]**, p. 8: `D_n^σ(x) = (−1)ⁿ 2^{3/2}/(σ³γ_n) H_n(√2x/σ) exp(−|x|²/σ²)`. -/
theorem section_4_2_filter (σ : ℝ) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ n x =
      ((-1) ^ n * 2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0) *
        Real.exp (-euclideanNormSq x / σ ^ 2)) • quaternionHermite n ((√2 / σ) • x) :=
  quaternionHermiteFilter_eq σ n x

/-- **[BDeSSqh, §4.2]**, p. 8: `D_n^σ(x) = 2^{(3−n)/2} σ^{n−3}/γ_n ∂ⁿ exp(−|x|²/σ²)`. -/
theorem section_4_2_filter_derivative {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ n x =
      (2 ^ ((3 - (n : ℝ)) / 2) * σ ^ ((n : ℝ) - 3) / cliffordHermiteTransformConst 3 n 0) •
        spaceQuaternionDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • (1 : Quaternion ℝ)) x :=
  quaternionHermiteFilter_eq_iterate_spaceQuaternionDirac hσ n x

/-- **[BDeSSqh, §4.2]**, p. 8: `D̂_n^σ(u) = (iσ)ⁿ/(γ_n 2^{n/2}) (2π)^{3/2} ξⁿ ρⁿ exp(−σ²ρ²/4)`,
`u = ρ ξ`, `ξ ∈ S²`. -/
theorem section_4_2_filter_fourier {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (ρ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    quaternionFourier (quaternionHermiteFilter σ n) (ρ • ξ) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst 3 n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((2 * π) ^ ((3 : ℝ) / 2) : ℝ) * ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) •
        quaternionToComplex (pureQuaternion (WithLp.ofLp ξ) ^ n) :=
  quaternionFourier_quaternionHermiteFilter hσ n ρ hξ

/-- **[BDeSSqh, §4.2]**, p. 8: for a real-valued signal the coefficients are scalar for even `n` … -/
theorem section_4_2_real_signal_even (σ : ℝ) (L : EuclideanPoint 3 → ℝ) {n : ℕ} (hn : Even n)
    (p : EuclideanPoint 3) : ∃ r : ℝ, quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) n p = r :=
  quaternionHermiteCoeff_ofReal_even σ L hn p

/-- **[BDeSSqh, §4.2]**, p. 8: … and `ℍ^{(p)}`-valued for odd `n`. -/
theorem section_4_2_real_signal_odd (σ : ℝ) (L : EuclideanPoint 3 → ℝ) {n : ℕ} (hn : Odd n)
    (p : EuclideanPoint 3) : (quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) n p).re = 0 :=
  re_quaternionHermiteCoeff_ofReal_odd σ L hn p

end

/-! ## §4.3: analysis of a pure quaternion-valued signal -/

section

open Matrix

/-- **[BDeSSqh, §4.3]**, p. 9: `H_{2N+1}(x) = B_N(|x|) x`, `B_N` a scalar polynomial of degree `N`
in `|x|²`. -/
theorem section_4_3_odd_hermite (N : ℕ) :
    (quaternionHermiteOddPoly N).natDegree = N ∧ ∀ x : EuclideanPoint 3,
      quaternionHermite (2 * N + 1) x = (quaternionHermiteOddPoly N).eval (euclideanNormSq x) • pureQuaternion x :=
  quaternionHermite_two_mul_add_one N

/-- **[BDeSSqh, §4.3]**, p. 9: `D_{2N+1}^σ(x) = −2^{3/2}/(σ³γ_{2N+1}) H_{2N+1}(√2x/σ) exp(−|x|²/σ²)
= −4/(σ⁴γ_{2N+1}) exp(−|x|²/σ²) B_N(√2|x|/σ) x`. -/
theorem section_4_3_odd_filter {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ (2 * N + 1) x =
        (-(2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) *
          Real.exp (-euclideanNormSq x / σ ^ 2)) • quaternionHermite (2 * N + 1) ((√2 / σ) • x) ∧
      quaternionHermiteFilter σ (2 * N + 1) x =
        (-(4 / (σ ^ 4 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) * Real.exp (-euclideanNormSq x / σ ^ 2) *
          (quaternionHermiteOddPoly N).eval (euclideanNormSq ((√2 / σ) • x))) • pureQuaternion x :=
  quaternionHermiteFilter_two_mul_add_one hσ N x

/-- **[BDeSSqh, §4.3]**, p. 9: `D_{2N+1}^σ(x) = D̃_{2N+1}^σ(x) x`, the scalar factor depending on
`|x|²`. -/
theorem section_4_3_odd_filter_factor {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ (2 * N + 1) x =
      quaternionHermiteOddFilterFactor σ N (euclideanNormSq x) • pureQuaternion x :=
  quaternionHermiteFilter_eq_factor_smul hσ N x

/-- **[BDeSSqh, §4.3]**, p. 9: the coefficient of odd order of `L = f e₁ + g e₂ + h e₁₂`,
`L_{2N+1}^σ(p) = ∫ L(x) D(p − x) = ∫ D̃(p − x) L(x)(p − x)
= −∫ D̃(p − x)⟨L(x), p − x⟩ + ∫ D̃(p − x)[L(x) × (p − x)] = L^{σ;0} + L^{σ;1}`. -/
theorem section_4_3_split {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (l : EuclideanPoint 3 → EuclideanPoint 3)
    (p : EuclideanPoint 3)
    (hint : Integrable fun x => pureQuaternion (l x) * quaternionHermiteFilter σ (2 * N + 1) (p - x)) :
    quaternionHermiteCoeff σ (fun x => pureQuaternion (l x)) (2 * N + 1) p =
        ∫ x, pureQuaternion (l x) * quaternionHermiteFilter σ (2 * N + 1) (p - x) ∧
      ∫ x, pureQuaternion (l x) * quaternionHermiteFilter σ (2 * N + 1) (p - x) =
        ∫ x, quaternionHermiteOddFilterFactor σ N (euclideanNormSq (p - x)) •
          (pureQuaternion (l x) * pureQuaternion (p - x)) ∧
      ∫ x, pureQuaternion (l x) * quaternionHermiteFilter σ (2 * N + 1) (p - x) =
        -((∫ x, quaternionHermiteOddFilterFactor σ N (euclideanNormSq (p - x)) * (l x ⬝ᵥ (p - x)) : ℝ) :
          Quaternion ℝ) +
        ∫ x, quaternionHermiteOddFilterFactor σ N (euclideanNormSq (p - x)) •
          pureQuaternion (crossProduct (l x) (p - x)) :=
  quaternionHermiteCoeff_two_mul_add_one_split hσ N l p hint

/-- **[BDeSSqh, §4.3]**, p. 9: "in the integral defining the scalar part there are no contributions
in the direction orthogonal to the signal, whereas in the integral defining the pure quaternion part
there are no contributions in the direction of the signal itself". -/
theorem section_4_3_directions (L w : EuclideanPoint 3) :
    L ⬝ᵥ w = L ⬝ᵥ ((L ⬝ᵥ w / L ⬝ᵥ L) • L) ∧
      crossProduct L w = crossProduct L (w - (L ⬝ᵥ w / L ⬝ᵥ L) • L) :=
  dotProduct_crossProduct_projection L w

/-- **[BDeSSqh, §4.3]**, p. 9: the coefficients of even order of an `ℍ^{(p)}`-valued signal are
`ℍ^{(p)}`-valued. -/
theorem section_4_3_even_pure (σ : ℝ) {L : EuclideanPoint 3 → Quaternion ℝ} (hL : ∀ x, (L x).re = 0)
    {n : ℕ} (hn : Even n) (p : EuclideanPoint 3) : (quaternionHermiteCoeff σ L n p).re = 0 :=
  re_quaternionHermiteCoeff_pure_even σ hL hn p

end

/-! ## §5.1: the one-dimensional continuous wavelet transform -/

section

open MeasureTheory Filter Set Topology ClassicalAnalysis

/-- **[BDeSSqh, §5.1]**, p. 10: the one-dimensional CWT
`L(x) → L(a, b) = ∫_{−∞}^{+∞} \overline{g^{a,b}}(x) L(x) dx`. -/
theorem section_5_1_cwt (g L : ℝ → ℂ) (a b : ℝ) :
    continuousWaveletTransform g L a b =
      ∫ x, (starRingEnd ℂ) (waveletDilateTranslate g a b x) * L x :=
  rfl

/-- **[BDeSSqh, §5.1]**, p. 10: the dilate translate
`g^{a,b}(x) = (1/√a) g((x − b)/a)`, `a > 0`, `b ∈ ℝ`. -/
theorem section_5_1_dilate_translate (g : ℝ → ℂ) (a b x : ℝ) :
    waveletDilateTranslate g a b x = ((√a)⁻¹ : ℝ) • g ((x - b) / a) :=
  rfl

/-- **[BDeSSqh, §5.1]**, p. 10: the admissibility constant
`C_g := ∫_{−∞}^{+∞} |ĝ(ξ)|²/|ξ| dξ`, `ĝ(ξ) = ∫ e^{−iξx} g(x) dx`. -/
theorem section_5_1_admissibility_const (g : ℝ → ℂ) :
    waveletAdmissibilityConst g =
      ∫ ξ : ℝ, ‖∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * g x‖ ^ 2 / |ξ| :=
  rfl

/-- **[BDeSSqh, §5.1]**, p. 10: "In the case where `g` is also `L₁`, this admissibility
condition implies that `g` has mean value zero". -/
theorem section_5_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) :
    ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSSqh, §5.1]**, p. 10: "… is oscillating" (for real `g`, not a.e. zero: it takes
positive values and negative values on sets of positive measure). -/
theorem section_5_1_oscillating {g : ℝ → ℝ} (hg : Integrable g)
    (hC : WaveletAdmissible fun x => (g x : ℂ)) (hne : ¬ g =ᵐ[volume] 0) :
    0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSSqh, §5.1]**, p. 10: "… and decays to zero at infinity" (in the `L¹` sense,
`∫_{|x|>R} |g| → 0`; true for every `g ∈ L¹`). -/
theorem section_5_1_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) :=
  tendsto_integral_norm_abs_gt hg

end

/-! ## §5.2: the `ℍ`-Hermite wavelets -/

section

open Real MeasureTheory SchwartzMap ClassicalAnalysis
open scoped RealInnerProductSpace

/-- **[BDeSSqh, §5.2]**, p. 10: "The orthogonality relation (4) implies that for `n > 0`
`∫_{ℝ³} exp(−|x|²/2) H_n(x) dV(x) = 0`." -/
theorem section_5_2_integral_eq_zero {n : ℕ} (hn : 0 < n) :
    ∫ x, Real.exp (-euclideanNormSq x / 2) • quaternionHermite n x = 0 :=
  integral_exp_smul_quaternionHermite hn

/-- **[BDeSSqh, §5.2]**, p. 11: `ψ_n(x) = exp(−|x|²/2) H_n(x) = (−1)ⁿ ∂ⁿ exp(−|x|²/2)`. -/
theorem section_5_2_wavelet_eq (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteWavelet n x =
      ((-1 : ℝ) ^ n) • spaceQuaternionDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : Quaternion ℝ)) x :=
  quaternionHermiteWavelet_eq_iterate_spaceQuaternionDirac n x

/-- **[BDeSSqh, §5.2]**, p. 11: "the `L₁ ∩ L₂`-functions `ψ_n`", `L₁`. -/
theorem section_5_2_integrable (n : ℕ) : Integrable (quaternionHermiteWavelet n) :=
  integrable_quaternionHermiteWavelet n

/-- **[BDeSSqh, §5.2]**, p. 11: "the `L₁ ∩ L₂`-functions `ψ_n`", `L₂`. -/
theorem section_5_2_memLp_two (n : ℕ) : MemLp (quaternionHermiteWavelet n) 2 :=
  memLp_two_quaternionHermiteWavelet n

/-- **[BDeSSqh, §5.2]**, p. 11: "The `ℍ`-Hermite wavelets are alternatively scalar- or
`ℍ^{(p)}`-valued", scalar for even `n`. -/
theorem section_5_2_scalar_of_even {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    quaternionHermiteWavelet n x = ((quaternionHermiteWavelet n x).re : Quaternion ℝ) :=
  quaternionHermiteWavelet_eq_re_of_even hn x

/-- **[BDeSSqh, §5.2]**, p. 11: "… alternatively scalar- or `ℍ^{(p)}`-valued", `ℍ^{(p)}`-valued for
odd `n`. -/
theorem section_5_2_pure_of_odd {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    (quaternionHermiteWavelet n x).re = 0 :=
  quaternionHermiteWavelet_re_of_odd hn x

/-- **[BDeSSqh, §5.2]**, p. 11: `ψ̂_n(u) = (2π)^{3/2} (−i)ⁿ uⁿ exp(−|u|²/2)`. -/
theorem section_5_2_fourier (n : ℕ) (u : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier (quaternionHermiteWavelet n) u =
      (((2 * π) ^ ((3 : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        quaternionToComplex (pureQuaternion (WithLp.ofLp u) ^ n) :=
  quaternionFourier_quaternionHermiteWavelet n u

/-- **[BDeSSqh, §5.2]**, p. 11: "`ψ_n` has vanishing moments up to order `n − 1`:
`∫_{ℝ³} xʲ ψ_n(x) dV(x) = 0; j = 0, …, n − 1`." -/
theorem section_5_2_moments {n j : ℕ} (hj : j < n) :
    ∫ x, pureQuaternion x ^ j * quaternionHermiteWavelet n x = 0 :=
  integral_pow_mul_quaternionHermiteWavelet hj

end

/-! ## §5.3: the `ℍ`-Hermite continuous wavelet transform -/

section

open Real MeasureTheory SchwartzMap ClassicalAnalysis FourierTransform
open scoped RealInnerProductSpace

/-- **[BDeSSqh, §5.3]**, p. 11: `ψ_n^{a,b}(x) = a^{−3/2} ψ_n((x − b)/a)`. -/
theorem section_5_3_family (n : ℕ) (a : ℝ) (b x : EuclideanPoint 3) :
    quaternionHermiteWaveletFamily n a b x = (a ^ (-(3 : ℝ) / 2)) • quaternionHermiteWavelet n (a⁻¹ • (x - b)) :=
  rfl

/-- **[BDeSSqh, §5.3]**, p. 11: `ψ̂_n^{a,b}(u) = a^{3/2} exp(−i⟨b, u⟩) ψ̂_n(a u)`. -/
theorem section_5_3_family_fourier (n : ℕ) {a : ℝ} (ha : 0 < a) (b : EuclideanPoint 3)
    (u : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier (quaternionHermiteWaveletFamily n a b) u =
      ((a ^ ((3 : ℝ) / 2) : ℝ) * Complex.exp (-(Complex.I * (⟪WithLp.toLp 2 b, u⟫ : ℝ)))) •
        quaternionFourier (quaternionHermiteWavelet n) (a • u) :=
  quaternionFourier_quaternionHermiteWaveletFamily n ha b u

/-- **[BDeSSqh, (7)]**, p. 12, first line: `F_n(a, b) = ∫ \overline{ψ_n^{a,b}}(x) F(x) dV(x)`. -/
theorem equation_7_def (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    quaternionHermiteCWT F n a b = ∫ x, star (quaternionHermiteWaveletFamily n a b x) * F x :=
  rfl

/-- **[BDeSSqh, (7)]**, p. 12, second line:
`F_n(a, b) = a^{−3/2} ∫ exp(−|x − b|²/(2a²)) \overline{H_n}((x − b)/a) F(x) dV(x)`. -/
theorem equation_7 (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    quaternionHermiteCWT F n a b =
      (a ^ (-(3 : ℝ) / 2)) • ∫ x, Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2)) •
        (star (quaternionHermite n (a⁻¹ • (x - b))) * F x) :=
  quaternionHermiteCWT_eq F n a b

/-- **[BDeSSqh, §5.3]**, p. 12: `F_n(a, b) = (2π)^{−3} ∫ \overline{ψ̂_n^{a,b}}(u) F̂(u) dV(u)`, for an
`ℍ`-valued Schwartz signal `F`. -/
theorem section_5_3_fourier_first {n : ℕ} {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x))
    (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      ((((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume fun u =>
        quaternionConjC (quaternionFourier (quaternionHermiteWaveletFamily n a b) u) * quaternionFourier F u :=
  quaternionToComplex_quaternionHermiteCWT_eq_fourier n ha f hF b

/-- **[BDeSSqh, §5.3]**, p. 12: `F_n(a, b) = a^{3/2}/(2π)³ ∫ exp(i⟨b, u⟩) \overline{ψ̂_n}(a u) F̂(u) dV(u)`. -/
theorem section_5_3_fourier_second {n : ℕ} {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x))
    (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      (((a ^ ((3 : ℝ) / 2) / (2 * π) ^ 3 : ℝ)) : ℂ) • quaternionIntegralC volume fun u =>
        Complex.exp (Complex.I * (⟪WithLp.toLp 2 b, u⟫ : ℝ)) •
          (quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u) :=
  quaternionToComplex_quaternionHermiteCWT_eq_exp n ha f hF b

/-- **[BDeSSqh, §5.3]**, p. 12: `F_n(a, b) = a^{3/2}/(2π)³ (\overline{ψ̂_n}(a u) F̂(u))^(−b)`. -/
theorem section_5_3_fourier_third {n : ℕ} {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x))
    (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      (((a ^ ((3 : ℝ) / 2) / (2 * π) ^ 3 : ℝ)) : ℂ) • quaternionFourierC (fun u =>
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u)
          (-WithLp.toLp 2 b) :=
  quaternionToComplex_quaternionHermiteCWT_eq_quaternionFourierC n ha f hF b

/-- **[BDeSSqh, §5.3]**, p. 12: "the `ℍ`-Hermite CWT will map `L₂(ℝ³)` into a weighted `L₂`-space on
`ℝ₊ × ℝ³`", and p. 13: "maps `L₂(ℝ³)` into `L₂(ℝ₊ × ℝ³, C_n^{−1} a^{−4})`". -/
theorem section_5_3_maps_into {n : ℕ} (hn : 1 ≤ n) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    Integrable (fun p : ℝ × EuclideanPoint 3 => (p.1 ^ 4)⁻¹ * ‖quaternionHermiteCWT F n p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod volume) :=
  integrable_inv_mul_norm_sq_quaternionHermiteCWT hn f hF

/-- **[BDeSSqh, §5.3]**, p. 12: the inner product
`[F_n, G_n] = C_n^{−1} ∫_{ℝ³} ∫₀^{+∞} \overline{F_n(a, b)} G_n(a, b) da/a⁴ dV(b)`. -/
theorem section_5_3_inner (F G : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) :
    quaternionHermiteCWTInner F G n =
      (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ),
        (a ^ 4)⁻¹ • (star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b) :=
  rfl

/-- **[BDeSSqh, §5.3]**, p. 12: the Parseval formula `⟨F, G⟩ = [F_n, G_n]`, `⟨F, G⟩ = ∫ F̄ G`. -/
theorem section_5_3_parseval {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionHermiteCWTInner F G n = ∫ x, star (F x) * G x :=
  quaternionHermiteCWTInner_eq hn f g hF hG

/-- **[BDeSSqh, §5.3]**, p. 12, the first line of the chain:
`[F_n, G_n] = C_n^{−1}/(2π)⁶ ∫_{ℝ³} ∫₀^{+∞} \overline{(\overline{ψ̂_n}(a u) F̂(u))^(−b)}
(\overline{ψ̂_n}(a u) Ĝ(u))^(−b) da/a dV(b)`. -/
theorem section_5_3_parseval_chain_first (n : ℕ) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
      (((cliffordHermiteAdmissibility 3 n)⁻¹ / (2 * π) ^ 6 : ℝ) : ℂ) • quaternionIntegralC volume fun b =>
        quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
          (quaternionConjC (quaternionFourierC (fun u =>
              quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u)
              (-WithLp.toLp 2 b)) *
            quaternionFourierC (fun u =>
              quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier G u)
              (-WithLp.toLp 2 b)) :=
  quaternionToComplex_quaternionHermiteCWTInner_eq_fourierC n f g hF hG

/-- **[BDeSSqh, §5.3]**, p. 12, the second line of the chain:
`[F_n, G_n] = C_n^{−1}/(2π)³ ∫_{ℝ³} ∫₀^{+∞} \overline{F̂(u)} ψ̂_n(a u) \overline{ψ̂_n}(a u) Ĝ(u) da/a dV(u)`. -/
theorem section_5_3_parseval_chain_second {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
      (((cliffordHermiteAdmissibility 3 n)⁻¹ / (2 * π) ^ 3 : ℝ) : ℂ) • quaternionIntegralC volume fun u =>
        quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
          (quaternionConjC (quaternionFourier F u) * quaternionFourier (quaternionHermiteWavelet n) (a • u) *
            quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier G u) :=
  quaternionToComplex_quaternionHermiteCWTInner_eq_integral_fourier hn f g hF hG

/-- **[BDeSSqh, §5.3]**, p. 12: "If we put `∫₀^{+∞} ψ̂_n(a u) \overline{ψ̂_n}(a u) da/a = C_n`", true for
every `u ≠ 0` with the `C_n` of p. 13. -/
theorem section_5_3_admissibility {n : ℕ} (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    quaternionIntegralC (volume.restrict (Set.Ioi 0)) (fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
        (quaternionFourier (quaternionHermiteWavelet n) (a • u) *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)))) =
      ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • 1 :=
  quaternionIntegralC_inv_smul_quaternionFourier_mul_quaternionConjC hn hu

/-- **[BDeSSqh, §5.3]**, p. 12: "we get the desired result
`[F_n, G_n] = (2π)^{−3} ⟨F̂, Ĝ⟩ = ⟨F, G⟩`". -/
theorem section_5_3_parseval_fourier {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
        ((((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume
          (fun u => quaternionConjC (quaternionFourier F u) * quaternionFourier G u) ∧
      quaternionHermiteCWTInner F G n = ∫ x, star (F x) * G x :=
  quaternionToComplex_quaternionHermiteCWTInner hn f g hF hG

/-- **[BDeSSqh, §5.3]**, p. 13: "the `ℍ`-Hermite CWT will be an isometry between two `L₂`-spaces":
`C_n^{−1} ∫_{ℝ³} ∫₀^{+∞} |F_n(a, b)|² da/a⁴ dV(b) = ∫ |F|²`. -/
theorem section_5_3_isometry {n : ℕ} (hn : 1 ≤ n) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ *
        ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ * ‖quaternionHermiteCWT F n a b‖ ^ 2 =
      ∫ x, ‖F x‖ ^ 2 :=
  integral_integral_inv_mul_norm_sq_quaternionHermiteCWT hn f hF

/-- **[BDeSSqh, §5.3]**, p. 13: "`ψ̂_n(ξ) \overline{ψ̂_n}(ξ)` is `SO(3)`-invariant" (indeed `O(3)`). -/
theorem section_5_3_invariant (n : ℕ) (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier (quaternionHermiteWavelet n) (A ξ) *
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (A ξ)) =
      quaternionFourier (quaternionHermiteWavelet n) ξ *
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) ξ) :=
  quaternionFourier_mul_quaternionConjC_linearIsometryEquiv n A ξ

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = ∫₀^{+∞} ψ̂_n(r ω) \overline{ψ̂_n}(r ω) dr/r`, `ω ∈ S²`. -/
theorem section_5_3_admissibility_const_first {n : ℕ} (hn : 1 ≤ n) {ω : EuclideanSpace ℝ (Fin 3)}
    (hω : ‖ω‖ = 1) :
    ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • (1 : Quaternion ℂ) =
      quaternionIntegralC (volume.restrict (Set.Ioi 0)) (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) •
        (quaternionFourier (quaternionHermiteWavelet n) (r • ω) *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (r • ω)))) :=
  quaternionHermiteAdmissibility_eq_integral_Ioi hn hω

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = A_2^{−1} ∫_{ℝ³} ψ̂_n(ξ) \overline{ψ̂_n}(ξ)/|ξ|³ dV(ξ)`. -/
theorem section_5_3_admissibility_const_second (n : ℕ) :
    ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • (1 : Quaternion ℂ) =
      ((((sphereMeasure 3).real Set.univ)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume
        (fun ξ : EuclideanSpace ℝ (Fin 3) =>
          (((‖ξ‖ ^ 3)⁻¹ : ℝ) : ℂ) • (quaternionFourier (quaternionHermiteWavelet n) ξ *
            quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) ξ))) :=
  quaternionHermiteAdmissibility_eq_integral (n := n)

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = (2π)³/A_2 ∫_{ℝ³} |ξ|^{2n−3} exp(−|ξ|²) dV(ξ)`. -/
theorem section_5_3_admissibility_const_third {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility 3 n =
      (2 * π) ^ 3 / (sphereMeasure 3).real Set.univ *
        ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ ((2 * n : ℤ) - 3) * Real.exp (-‖ξ‖ ^ 2) :=
  quaternionHermiteAdmissibility_eq_integral_zpow hn

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = (2π)³ (n − 1)!/2 < +∞`. -/
theorem section_5_3_admissibility_const_value {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility 3 n = (2 * π) ^ 3 * (n - 1).factorial / 2 :=
  cliffordHermiteAdmissibility_eq (by norm_num) hn

/-- **[BDeSSqh, §5.3]**, p. 13: "but it is by no means a surjection onto this space". -/
theorem section_5_3_not_surjective (n : ℕ) :
    ∃ h : ℝ × EuclideanPoint 3 → Quaternion ℝ,
      Integrable (fun p => (p.1 ^ 4)⁻¹ * ‖h p‖ ^ 2) ((volume.restrict (Set.Ioi 0)).prod volume) ∧
      ∀ (F : EuclideanPoint 3 → Quaternion ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)),
        (∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) →
        ¬ (fun p : ℝ × EuclideanPoint 3 => quaternionHermiteCWT F n p.1 p.2) =ᵐ[(volume.restrict (Set.Ioi 0)).prod
          volume] h :=
  exists_not_ae_eq_quaternionHermiteCWT n

/-- **[BDeSSqh, (8)]**, p. 13, weak form: `F(x) = C_n^{−1} ∫_{ℝ³} ∫₀^{+∞} ψ_n^{a,b}(x) F_n(a, b) da/a⁴ dV(b)`
"to hold weakly in `L₂(ℝ³)`": paired with an `ℍ`-valued Schwartz `G`,
`C_n^{−1} ∫∫ ⟨G, ψ_n^{a,b}⟩ F_n(a, b) da/a⁴ dV(b) = ⟨G, F⟩`. -/
theorem equation_8 {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ •
        ((∫ x, star (G x) * quaternionHermiteWaveletFamily n a b x) * quaternionHermiteCWT F n a b) =
      ∫ x, star (G x) * F x :=
  quaternionHermiteCWT_reconstruction hn f g hF hG

/-- **[BDeSSqh, (8)]**, p. 13, second line:
`C_n^{−1} ∫∫ ψ_n^{a,b}(x) F_n(a, b) da/a⁴ dV(b) = [\overline{ψ_n^{a,b}}(x), F_n(a, b)]`. -/
theorem equation_8_bracket (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (x : EuclideanPoint 3) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ •
        (quaternionHermiteWaveletFamily n a b x * quaternionHermiteCWT F n a b) =
      quaternionScaleInner n (fun a b => star (quaternionHermiteWaveletFamily n a b x)) (quaternionHermiteCWT F n) :=
  quaternionScaleInner_star_quaternionHermiteWaveletFamily F n x

end

/-! ## §6: comparison with the `ℍ`-Hermite CWT -/

section

/-- **[BDeSSqh, §6]**, p. 14: `L_n^σ(p) = ∫ L(x) D_n^σ(p − x) dV(x)
= 2^{3/2}/(σ³γ_n) ∫ L(x) H_n(√2(x − p)/σ) exp(−|x − p|²/σ²) dV(x)`. -/
theorem section_6_coefficients (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p = ∫ x, L x * quaternionHermiteFilter σ n (p - x) ∧
      quaternionHermiteCoeff σ L n p =
        (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
          ∫ x, Real.exp (-euclideanNormSq (x - p) / σ ^ 2) • (L x * quaternionHermite n ((√2 / σ) • (x - p))) :=
  ⟨quaternionHermiteCoeff_eq_integral_filter σ L n p, quaternionHermiteCoeff_eq_exp σ L n p⟩

/-- **[BDeSSqh, (9)]**, p. 14, as printed — refuted: `exp(−|x − p|/(2μ²))`, the norm not squared,
fails for the constant signal `1`, `n = 0`, `p = 0` (its right side scales like `μ³`). -/
theorem equation_9_printed :
    ¬ ∀ μ : ℝ, 0 < μ → ∀ (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3),
      quaternionHermiteCoeff (√2 * μ) L n p =
        (1 / (μ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
          ∫ x, Real.exp (-euclideanNorm (x - p) / (2 * μ ^ 2)) • (L x * quaternionHermite n (μ⁻¹ • (x - p))) :=
  not_forall_quaternionHermiteCoeff_sqrt_two_mul_printed

/-- **[BDeSSqh, (9)]**, p. 14, corrected:
`L_n^{√2μ}(p) = 1/(μ³γ_n) ∫ L(x) H_n((x − p)/μ) exp(−|x − p|²/(2μ²)) dV(x)`. -/
theorem equation_9 {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3) :
    quaternionHermiteCoeff (√2 * μ) L n p =
      (1 / (μ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ x, Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) • (L x * quaternionHermite n (μ⁻¹ • (x - p))) :=
  quaternionHermiteCoeff_sqrt_two_mul hμ L n p

/-- **[BDeSSqh, §6]**, p. 14: "comparing (7) and (9)": `σ = √2μ` plays the role of the dilation `a`,
`p` that of the translation `b`, and the filters that of the wavelets:
`L_n^{√2μ}(p) = μ^{−3/2} γ_n^{−1} \overline{F_n(μ, p)}`, `F = L̄`. -/
theorem section_6_connection {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff (√2 * μ) L n p =
      (μ ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0)⁻¹ •
        star (quaternionHermiteCWT (fun x => star (L x)) n μ p) :=
  quaternionHermiteCoeff_sqrt_two_mul_eq_star_quaternionHermiteCWT hμ L n p

end

/-! ## §7: benchmarking the `ℍ`-Hermite filter function `D_1^σ` -/

section

open Real MeasureTheory Filter Set Topology ClassicalAnalysis

/-- **[BDeSSqh, §7]**, p. 15: the filter function
`D_1^σ(x) = 2^{3/2}/(σ³γ_1) H_1(−√2 x/σ) e^{−|x|²/σ²} = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}`. -/
theorem section_7_filter_D1 (σ γ : ℝ) (x : EuclideanPoint 3) :
    (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) •
        quaternionHermite 1 (-((√2 / σ) • x)) =
      (4 / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) • -(σ⁻¹ • pureQuaternion x) :=
  quaternionBenchmarkFilter_eq_hermite σ γ x

/-- **[BDeSSqh, §7]**, p. 15: `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dV(x)
= 4/(σ³γ_1) ∫ L(x) ((x − p)/σ) e^{−|x−p|²/σ²} dV(x)`. -/
theorem section_7_coefficient_L1 (σ γ : ℝ) (L : EuclideanPoint 3 → ℝ) (p : EuclideanPoint 3) :
    quaternionBenchmarkCoefficient σ γ L p =
      (4 / (σ ^ 3 * γ)) • ∫ x, (L x * rexp (-euclideanNormSq (x - p) / σ ^ 2)) •
        (σ⁻¹ • pureQuaternion (x - p)) :=
  quaternionBenchmarkCoefficient_eq σ γ L p

/-- **[BDeSSqh, §7]**, p. 15: "The `ℍ`-Hermite coefficients of the signal `L(x)` that
correspond with this filter function": the coefficient of order one of §4.2 is
`∫ L(x) D_1^σ(p − x) dV(x)` with `γ_1` the constant of §4.2. -/
theorem section_7_coefficient_L1_hermiteCoeff (σ : ℝ) (L : EuclideanPoint 3 → ℝ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) 1 p =
      quaternionBenchmarkCoefficient σ (cliffordHermiteTransformConst 3 1 0) L p :=
  quaternionHermiteCoeff_one σ L p

/-- **[BDeSSqh, §7]**, p. 15: the infinite rod `δ(y)δ(z)`,
`L_1^σ(p) = −4√π/(σ³γ_1) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e₂ + p_3e₁₂)`. -/
theorem section_7_infinite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionInfiniteRodCoefficient σ γ p =
      (-(4 * √π / (σ ^ 3 * γ)) * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
        (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) :=
  quaternionInfiniteRodCoefficient_eq hσ γ p

/-- **[BDeSSqh, §7]**, p. 15: the infinite rod's coefficients "decay rapidly to zero for
`(p_2, p_3) → ∞`" (faster than any power, uniformly in `p_1`). -/
theorem section_7_infinite_rod_decay {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (k : ℕ) :
    Tendsto (fun p : EuclideanPoint 3 =>
        (p 1 ^ 2 + p 2 ^ 2) ^ k • quaternionInfiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanPoint 3 => p 1 ^ 2 + p 2 ^ 2) atTop) (𝓝 0) :=
  tendsto_pow_smul_quaternionInfiniteRodCoefficient hσ γ k

/-- **[BDeSSqh, §7]**, p. 15: the infinite rod's coefficients "are zero in the sampling points on
the `x`-axis". -/
theorem section_7_infinite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {p : EuclideanPoint 3}
    (h₂ : p 1 = 0) (h₃ : p 2 = 0) : quaternionInfiniteRodCoefficient σ γ p = 0 :=
  quaternionInfiniteRodCoefficient_eq_zero hσ γ h₂ h₃

/-- **[BDeSSqh, §7]**, p. 15: the thin plate `δ(z)`,
`F_1^σ(p) = −4π/(σ²γ_1) e^{−p_3²/σ²} p_3 e₁₂`. -/
theorem section_7_thin_plate {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionThinPlateCoefficient σ γ p =
      (-(4 * π / (σ ^ 2 * γ)) * rexp (-p 2 ^ 2 / σ ^ 2) * p 2) • pureQuaternionUnit 2 :=
  quaternionThinPlateCoefficient_eq hσ γ p

/-- **[BDeSSqh, §7]**, p. 16: the thin plate's coefficients "are zero in the sampling points of
the `(x, y)`-plane". -/
theorem section_7_thin_plate_plane {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {p : EuclideanPoint 3}
    (h : p 2 = 0) : quaternionThinPlateCoefficient σ γ p = 0 :=
  quaternionThinPlateCoefficient_eq_zero hσ γ h

/-- **[BDeSSqh, §7]**, p. 16: the thin plate's coefficients "vanish for `p_3 → ∞`". -/
theorem section_7_thin_plate_decay {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionThinPlateCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => |p 2|) atTop) (𝓝 0) :=
  tendsto_quaternionThinPlateCoefficient hσ γ

/-- **[BDeSSqh, §7]**, p. 16: the semi-infinite rod `δ(y)δ(z)Y(x)`,
`R_1^σ(p) = e₁ (2/(σ²γ_1) e^{−|p|²/σ²}) − 2√π/(σ³γ_1) (1 + erf(p_1/σ)) e^{−p_2²/σ²}
e^{−p_3²/σ²} (p_2e₂ + p_3e₁₂)`. -/
theorem section_7_semi_infinite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionSemiInfiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-euclideanNormSq p / σ ^ 2)) • pureQuaternionUnit 0 -
        (2 * √π / (σ ^ 3 * γ) * (1 + erf (p 0 / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) :=
  quaternionSemiInfiniteRodCoefficient_eq hσ γ p

/-- **[BDeSSqh, §7]**, p. 16: `erf(x) = 2/√π ∫_0^x e^{−t²} dt`. -/
theorem section_7_erf_def (x : ℝ) : erf x = 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2) :=
  rfl

/-- **[BDeSSqh, §7]**, p. 16: `R_1^σ(p_1e₁) = e₁ (2/(σ²γ_1) e^{−p_1²/σ²})`. -/
theorem section_7_semi_infinite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ t : ℝ) :
    quaternionSemiInfiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * rexp (-t ^ 2 / σ ^ 2)) • pureQuaternionUnit 0 :=
  quaternionSemiInfiniteRodCoefficient_axis hσ γ t

/-- **[BDeSSqh, §7]**, p. 16: "These coefficients have an extreme value at the origin." -/
theorem section_7_semi_infinite_rod_extreme {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    IsMaxOn (fun t : ℝ => (quaternionSemiInfiniteRodCoefficient σ γ
      (t • standardBasisVector 0)).imI) univ 0 :=
  isMaxOn_quaternionSemiInfiniteRodCoefficient_axis hσ hγ

/-- **[BDeSSqh, §7]**, p. 16: "for `p_1 → −∞`, independently of `p_2` and `p_3`, the
coefficients vanish". -/
theorem section_7_semi_infinite_rod_atBot {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionSemiInfiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atBot) (𝓝 0) :=
  tendsto_quaternionSemiInfiniteRodCoefficient_atBot hσ γ

/-- **[BDeSSqh, §7]**, p. 16: "for `p_1 → +∞` they become perpendicular to the `x`-axis": they
approach the infinite rod's coefficients, uniformly in `(p_2, p_3)`. -/
theorem section_7_semi_infinite_rod_atTop {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => quaternionSemiInfiniteRodCoefficient σ γ p -
        quaternionInfiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) :=
  tendsto_quaternionSemiInfiniteRodCoefficient_sub_atTop hσ γ

/-- **[BDeSSqh, §7]**, p. 16: the `e₁`-component vanishes for `p_1 → +∞`. -/
theorem section_7_semi_infinite_rod_atTop_e1 {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => (quaternionSemiInfiniteRodCoefficient σ γ p).imI)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) :=
  tendsto_quaternionSemiInfiniteRodCoefficient_imI_atTop hσ γ

/-- **[BDeSSqh, §7]**, p. 16: the finite rod `δ(y)δ(z)χ_{[−1,1]}(x)`,
`T_1^σ(p) = e₁ 2/(σ²γ_1) e^{−(p_2²+p_3²)/σ²} (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})
− (p_2e₂ + p_3e₁₂) 2√π/(σ³γ_1) (erf((1+p_1)/σ) − erf((p_1−1)/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²}`. -/
theorem section_7_finite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionFiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) *
          (rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2))) • pureQuaternionUnit 0 -
        (2 * √π / (σ ^ 3 * γ) * (erf ((1 + p 0) / σ) - erf ((p 0 - 1) / σ)) *
          rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
          (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) :=
  quaternionFiniteRodCoefficient_eq hσ γ p

/-- **[BDeSSqh, §7]**, p. 17: the finite rod's coefficients vanish, independently from `p_2`
and `p_3`, for `p_1 → +∞`. -/
theorem section_7_finite_rod_atTop {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionFiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) :=
  tendsto_quaternionFiniteRodCoefficient_atTop hσ γ

/-- **[BDeSSqh, §7]**, p. 17: the finite rod's coefficients vanish, independently from `p_2`
and `p_3`, for `p_1 → −∞`. -/
theorem section_7_finite_rod_atBot {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionFiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atBot) (𝓝 0) :=
  tendsto_quaternionFiniteRodCoefficient_atBot hσ γ

/-- **[BDeSSqh, §7]**, p. 17:
`T_1^σ(p_1e₁) = e₁ 2/(σ²γ_1) (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})`. -/
theorem section_7_finite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ t : ℝ) :
    quaternionFiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * (rexp (-(1 + t) ^ 2 / σ ^ 2) - rexp (-(1 - t) ^ 2 / σ ^ 2))) •
        pureQuaternionUnit 0 :=
  quaternionFiniteRodCoefficient_axis hσ γ t

/-- **[BDeSSqh, §7]**, p. 17, as printed, **refuted**: "They achieve a maximum value for
`p_1 = 1` and a minimum value for `p_1 = −1`" — false for every `σ > 0`, `γ_1 > 0` (the
`e₁`-component at `1` is `2/(σ²γ_1)(e^{−4/σ²} − 1) < 0 <` the one at `−1`). -/
theorem section_7_finite_rod_extrema_printed {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ (IsMaxOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ 1 ∧
      IsMinOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (-1)) :=
  not_isMaxOn_isMinOn_quaternionFiniteRodCoefficient_axis_printed hσ hγ

/-- **[BDeSSqh, §7]**, p. 17, corrected: the maximum is at `p_1 = −(1 + s*)`, just left of
`−1`, and the minimum at `p_1 = 1 + s*`, `s* > 0` the root of
`s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}`. -/
theorem section_7_finite_rod_extrema {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {s : ℝ} (hs0 : 0 < s)
    (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) :
    IsMaxOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (-(1 + s)) ∧
      IsMinOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (1 + s) :=
  isMaxOn_isMinOn_quaternionFiniteRodCoefficient_axis hσ hγ hs0 hs

/-- **[BDeSSqh, §7]**, p. 17, corrected: the root `s*` exists and is unique. -/
theorem section_7_finite_rod_root {σ : ℝ} (hσ : 0 < σ) :
    ∃! s, 0 < s ∧ s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2) :=
  existsUnique_finiteRodRoot hσ

/-- **[BDeSSqh, §7]**, p. 17, corrected: the maximum point tends to `−1` as `σ → 0⁺`. -/
theorem section_7_finite_rod_max_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsMaxOn (finiteRodProfile σ) univ q → |q + 1| < ε :=
  eventually_abs_add_one_lt_of_isMaxOn_finiteRodProfile hε

end

end CliffordAnalysis.BDeSSqh
