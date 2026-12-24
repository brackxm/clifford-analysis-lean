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
# The comparator challenge: [BDeSSqh]

Generated from `CliffordAnalysis/Literature/BrackxEtAlQuaternionHermiteTransform.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis

open Real MeasureTheory

open Real Polynomial MeasureTheory ClassicalAnalysis

open Matrix ClassicalAnalysis

open ClassicalAnalysis

open Matrix

open MeasureTheory Filter Set Topology ClassicalAnalysis

open Real MeasureTheory SchwartzMap ClassicalAnalysis

open scoped RealInnerProductSpace

open Real MeasureTheory SchwartzMap ClassicalAnalysis FourierTransform

open scoped RealInnerProductSpace

open Real MeasureTheory Filter Set Topology ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSSqh

open Real MeasureTheory

/-! ## §2: the classical Hermite transform -/

section

open Real Polynomial MeasureTheory ClassicalAnalysis

/-- **[BDeSSqh, §2]**, p. 3: the polynomials `G_n^σ` are orthonormal with respect to
`(Ṽ^σ(x))²`: `∫ (Ṽ^σ(x))² G_m^σ(x) G_n^σ(x) dx = δ_{m,n}`. -/
theorem section_2_orthonormal (σ : ℝ) (hσ : 0 < σ) (m n : ℕ) :
    ∫ x, hermiteWindow σ x ^ 2 * hermiteTransformPoly σ m x * hermiteTransformPoly σ n x =
      if m = n then 1 else 0 := sorry

/-- **[BDeSSqh, §2]**, p. 3: "these uniquely determined polynomials" — polynomials of degree
`n` with positive leading coefficient, orthonormal for `(Ṽ^σ)²`, are `G_n^σ = (2ⁿ n!)^{−1/2} Hₙ(x/σ)`. -/
theorem section_2_unique (σ : ℝ) (hσ : 0 < σ) (p : ℕ → ℝ[X])
    (hp : ∀ n, (p n).natDegree = n) (hpl : ∀ n, 0 < (p n).leadingCoeff)
    (hpo : ∀ m n, ∫ x, hermiteWindow σ x ^ 2 * (p m).eval x * (p n).eval x =
      if m = n then 1 else 0) (n : ℕ) (x : ℝ) :
    (p n).eval x = hermiteTransformPoly σ n x := sorry

/-- **[BDeSSqh, §2]**, p. 3: the weight function `W̃^σ(x) = ∑_k Ṽ^σ(x − kT)` converges. -/
theorem section_2_weight_summable (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    Summable fun k : ℤ => hermiteWindow σ (x - k * T) := sorry

/-- **[BDeSSqh, §2]**, p. 3: "The function `W̃^σ(x)`, the so-called weight function, is positive
for all `x`." -/
theorem section_2_weight_pos (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    0 < hermiteWeight σ T x := sorry

/-- **[BDeSSqh, §2, (1)]**, p. 2:
`L(x) = (W̃^σ(x))⁻¹ ∑_{k=−∞}^{+∞} L(x) Ṽ^σ(x − kT)`. -/
theorem equation_1 (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (x : ℝ) :
    L x = (hermiteWeight σ T x)⁻¹ * ∑' k : ℤ, L x * hermiteWindow σ (x - k * T) := sorry

/-- **[BDeSSqh, §2, (2)]**, p. 3: `Ṽ^σ(x − kT) L(x) = ∑_{n=0}^∞ L_n^σ(kT) K_n^σ(x − kT)`, read in
`L²(ℝ)` for `Ṽ^σ(· − kT) L ∈ L²(ℝ)` ("under very general conditions"). -/
theorem equation_2 (σ T : ℝ) (hσ : 0 < σ) (L : ℝ → ℝ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) • hermiteTransformLp σ n (k * T))
      (hL.toLp _) := sorry

/-- **[BDeSSqh, §2, (2)]**, p. 3: the `K_n^σ(· − a)`, `K_n^σ = Ṽ^σ G_n^σ`, are an orthonormal
basis of `L²(ℝ)` (the "orthogonal functions" of the decomposition). -/
theorem section_2_basis (σ : ℝ) (hσ : 0 < σ) (a : ℝ) :
    ⇑(hermiteTransformBasis hσ a) = fun n => hermiteTransformLp σ n a := sorry

/-- **[BDeSSqh, §2]**, p. 3: the Hermite coefficient
`L_n^σ(kT) = ∫ L(x) G_n^σ(x − kT) (Ṽ^σ(x − kT))² dx` is the coefficient of (2). -/
theorem section_2_coefficient (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    hermiteCoefficient σ L n (k * T) = inner ℝ (hermiteTransformLp σ n (k * T)) (hL.toLp _) := sorry

/-- **[BDeSSqh, §2]**, p. 3: `L_n^σ(kT)` is the convolution of `L` with `D_n^σ`, sampled at `kT`. -/
theorem section_2_convolution (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    hermiteCoefficient σ L n (k * T) =
      convolution L (hermiteFilter σ n) (ContinuousLinearMap.mul ℝ ℝ) volume (k * T) := sorry

/-- **[BDeSSqh, §2]**, p. 3: `D_n^σ(x) = σⁿ/√(2ⁿ n!) dⁿ/dxⁿ (1/(σ√π) exp(−x²/σ²))`. -/
theorem section_2_filter_derivative (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) *
      iteratedDeriv n (fun y => 1 / (σ * √π) * rexp (-y ^ 2 / σ ^ 2)) x := sorry

/-- **[BDeSSqh, §2]**, p. 3: the expansion into pattern functions
`L(x) = ∑_{n=0}^∞ ∑_{k=−∞}^{+∞} L_n^σ(kT) Q_n^σ(x − kT)`, `Q_n^σ = K_n^σ / W̃^σ`, in the paper's
order, read in `L²(ℝ)` for `L ∈ L²(ℝ)` with `∑_k ‖Ṽ^σ(· − kT) L‖_{L²} < ∞`. -/
theorem section_2_pattern (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume)
    (hs : Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)) :
    HasSum (fun n => ∑' k : ℤ,
        hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      (hL.toLp L) := sorry

/-- **[BDeSSqh, §2]**, p. 3: the pattern-function expansion for every `L ∈ L²(ℝ)`, in the order
in which it comes from (1) and (2): within the window `k`,
`Ṽ^σ(x − kT) L(x) / W̃^σ(x) = ∑ₙ L_n^σ(kT) Q_n^σ(x − kT)`. -/
theorem section_2_pattern_window (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) (k : ℤ) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) •
        (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      ((memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _) := sorry

/-- **[BDeSSqh, §2]**, p. 3: … and the windows reassemble `L`:
`∑_k Ṽ^σ(x − kT) L(x) / W̃^σ(x) = L(x)` in `L²(ℝ)`. -/
theorem section_2_pattern_windows (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) :
    HasSum (fun k : ℤ =>
        (memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _)
      (hL.toLp L) := sorry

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
      pureQuaternionUnit 1 = -(pureQuaternionUnit 0 * pureQuaternionUnit 2) := sorry

/-- **[BDeSSqh, §3]**, p. 4: `ē₁ = −e₁`, `ē₂ = −e₂`, `ē₁₂ = −e₁₂`. -/
theorem section_3_conjugation (j : Fin 3) : star (pureQuaternionUnit j) = -pureQuaternionUnit j := sorry

/-- **[BDeSSqh, §3]**, p. 4: the complex coefficients are conjugated too, `ī = −i`. -/
theorem section_3_conjugation_I : quaternionConjC (Complex.I • 1) = -(Complex.I • 1) := sorry

/-- **[BDeSSqh, §3]**, p. 4: `x = x e₁ + y e₂ + z e₁₂`. -/
theorem section_3_embedding (x : EuclideanPoint 3) :
    pureQuaternion x = x 0 • pureQuaternionUnit 0 + x 1 • pureQuaternionUnit 1 + x 2 • pureQuaternionUnit 2 := sorry

/-- **[BDeSSqh, (3)]**, p. 4: `x x' = −xx' − yy' − zz' + (yz' − y'z)e₁ + (x'z − xz')e₂
+ (xy' − x'y)e₁₂`. -/
theorem equation_3 (x x' : EuclideanPoint 3) :
    pureQuaternion x * pureQuaternion x' =
      ⟨-(x 0 * x' 0) - x 1 * x' 1 - x 2 * x' 2, x 1 * x' 2 - x' 1 * x 2, x' 0 * x 2 - x 0 * x' 2,
        x 0 * x' 1 - x' 0 * x 1⟩ := sorry

/-- **[BDeSSqh, §3]**, p. 4: `⟨x, x'⟩ = Re(x̄ x') = xx' + yy' + zz'`. -/
theorem section_3_scalar_product (x x' : EuclideanPoint 3) :
    (star (pureQuaternion x) * pureQuaternion x').re = x ⬝ᵥ x' := sorry

/-- **[BDeSSqh, §3]**, p. 4: `x x' = −⟨x, x'⟩ + x × x'`. -/
theorem section_3_product_cross (x x' : EuclideanPoint 3) :
    pureQuaternion x * pureQuaternion x' =
      -((x ⬝ᵥ x' : ℝ) : Quaternion ℝ) + pureQuaternion (crossProduct x x') := sorry

/-- **[BDeSSqh, §3]**, p. 4: `x² = −x̄ x = −⟨x, x⟩ = −|x|²`. -/
theorem section_3_square (x : EuclideanPoint 3) :
    pureQuaternion x ^ 2 = -(star (pureQuaternion x) * pureQuaternion x) ∧
      pureQuaternion x ^ 2 = -((x ⬝ᵥ x : ℝ) : Quaternion ℝ) ∧
      pureQuaternion x ^ 2 = -((euclideanNormSq x : ℝ) : Quaternion ℝ) := sorry

/-- **[BDeSSqh, §3]**, p. 5: each non-zero pure quaternion has the inverse `x⁻¹ = x̄/|x|²`. -/
theorem section_3_inverse {x : EuclideanPoint 3} (hx : x ≠ 0) :
    (pureQuaternion x)⁻¹ = (euclideanNormSq x)⁻¹ • star (pureQuaternion x) := sorry

/-- **[BDeSSqh, §3]**, p. 5: `∂ = ∂_x e₁ + ∂_y e₂ + ∂_z e₁₂` splits the Laplacian,
`∂² = −(∂_x² + ∂_y² + ∂_z²)`, on `C²` functions. -/
theorem section_3_dirac_sq {F : EuclideanPoint 3 → Quaternion ℝ} (hF : ContDiff ℝ 2 F)
    (x : EuclideanPoint 3) :
    spaceQuaternionDirac (spaceQuaternionDirac F) x =
      -∑ j, spaceQuaternionPartial j (spaceQuaternionPartial j F) x := sorry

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
          smoothScalarPartial 0 g x - smoothScalarPartial 1 f x = 0) := sorry

/-- **[BDeSSqh, §3]**, p. 5: the Fourier transform `F̂(u) = ∫ exp(−i⟨x, u⟩) F(x) dV(x)`. -/
theorem section_3_fourier (F : EuclideanPoint 3 → Quaternion ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier F u = quaternionOfCoordC (∫ x : EuclideanSpace ℝ (Fin 3),
      Complex.exp (-(Complex.I * (inner ℝ x u : ℝ))) • quaternionCoordC (F (WithLp.ofLp x))) := sorry

end

/-! ## §4.1: the `ℍ`-Hermite polynomials -/

section

/-- **[BDeSSqh, §4.1]**, p. 6: `H_n(x) = (−1)ⁿ exp(|x|²/2) ∂ⁿ exp(−|x|²/2)`. -/
theorem section_4_1_rodrigues (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite n x =
      ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
        spaceQuaternionDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : Quaternion ℝ)) x := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: `H₀ = 1`, `H₁ = x`, `H₂ = x² + 3 = −r² + 3`, `H₃ = x³ + 5x`,
`H₄ = x⁴ + 10x² + 15 = r⁴ − 10r² + 15`, `r = |x|`. -/
theorem section_4_1_first (x : EuclideanPoint 3) :
    quaternionHermite 0 x = 1 ∧ quaternionHermite 1 x = pureQuaternion x ∧
      quaternionHermite 2 x = pureQuaternion x ^ 2 + 3 ∧
      quaternionHermite 2 x = ((-euclideanNormSq x + 3 : ℝ) : Quaternion ℝ) ∧
      quaternionHermite 3 x = pureQuaternion x ^ 3 + 5 * pureQuaternion x ∧
      quaternionHermite 4 x = pureQuaternion x ^ 4 + 10 * pureQuaternion x ^ 2 + 15 ∧
      quaternionHermite 4 x = ((euclideanNormSq x ^ 2 - 10 * euclideanNormSq x + 15 : ℝ) : Quaternion ℝ) := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: `H₃(x) = (−r³ + 5r) ω`, `x = r ω`, `ω = x/r`. -/
theorem section_4_1_third_polar {x : EuclideanPoint 3} (hx : x ≠ 0) :
    quaternionHermite 3 x =
      (-√(euclideanNormSq x) ^ 3 + 5 * √(euclideanNormSq x)) •
        ((√(euclideanNormSq x))⁻¹ • pureQuaternion x) := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: the spherical co-ordinates `x = r ω`, `r = |x|`,
`ω = sin θ cos φ e₁ + sin θ sin φ e₂ + cos θ e₁₂`, `θ ∈ [0, π]`, `φ ∈ [0, 2π]`. -/
theorem section_4_1_spherical (x : EuclideanPoint 3) :
    ∃ r θ φ : ℝ, r = √(euclideanNormSq x) ∧ θ ∈ Set.Icc 0 π ∧ φ ∈ Set.Icc 0 (2 * π) ∧
      pureQuaternion x = r • (Real.sin θ * Real.cos φ) • pureQuaternionUnit 0 +
        r • (Real.sin θ * Real.sin φ) • pureQuaternionUnit 1 + r • Real.cos θ • pureQuaternionUnit 2 := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_k(x)` is a polynomial of degree `k` in the variable `x`". -/
theorem section_4_1_degree (k : ℕ) (x : EuclideanPoint 3) :
    (hermiteRadial 3 k).natDegree = k ∧ quaternionHermite k x = Polynomial.aeval (pureQuaternion x) (hermiteRadial 3 k) := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_{2k}(x)` only contains even powers, while `H_{2k+1}(x)` only
contains odd ones". -/
theorem section_4_1_parity {n j : ℕ} (hj : j % 2 ≠ n % 2) : (hermiteRadial 3 n).coeff j = 0 := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_{2k}(x)` is real valued". -/
theorem section_4_1_real {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    quaternionHermite n x = ((hermiteRadialProfile 3 n (euclideanNormSq x) : ℝ) : Quaternion ℝ) := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: "`H_{2k+1}(x)` is `ℍ^{(p)}`-valued". -/
theorem section_4_1_pure {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    quaternionHermite n x = hermiteRadialProfile 3 n (euclideanNormSq x) • pureQuaternion x ∧
      (quaternionHermite n x).re = 0 := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: the recurrence relation `H_{n+1}(x) = (x − ∂) H_n(x)`. -/
theorem section_4_1_recurrence (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite (n + 1) x =
      pureQuaternion x * quaternionHermite n x - spaceQuaternionDirac (quaternionHermite n) x := sorry

/-- **[BDeSSqh, (4)]**, p. 6: `∫ exp(−|x|²/2) H̄_k(x) H_l(x) dV(x) = γ_k δ_{k,l}`. -/
theorem equation_4 (k l : ℕ) :
    ∫ x : EuclideanPoint 3, Real.exp (-euclideanNormSq x / 2) •
        (star (quaternionHermite k x) * quaternionHermite l x) =
      if k = l then ((cliffordHermiteTransformConst 3 k 0 : ℝ) : Quaternion ℝ) else 0 := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: `γ_{2p} = 2^{2p+3/2} p! π^{3/2} Γ(3/2 + p)/Γ(3/2)`. -/
theorem section_4_1_gamma_even (p : ℕ) :
    cliffordHermiteTransformConst 3 (2 * p) 0 =
      2 ^ (2 * (p : ℝ) + 3 / 2) * p.factorial * π ^ ((3 : ℝ) / 2) *
        Real.Gamma (3 / 2 + p) / Real.Gamma (3 / 2) := sorry

/-- **[BDeSSqh, §4.1]**, p. 6: `γ_{2p+1} = 2^{2p+3/2+1} p! π^{3/2} Γ(3/2 + p + 1)/Γ(3/2)`. -/
theorem section_4_1_gamma_odd (p : ℕ) :
    cliffordHermiteTransformConst 3 (2 * p + 1) 0 =
      2 ^ (2 * (p : ℝ) + 3 / 2 + 1) * p.factorial * π ^ ((3 : ℝ) / 2) *
        Real.Gamma (3 / 2 + p + 1) / Real.Gamma (3 / 2) := sorry

end

/-! ## §4.2: the `ℍ`-Hermite transform -/

section

open ClassicalAnalysis

/-- **[BDeSSqh, §4.2]**, p. 7: the window `V^σ(x) = exp(−|x|²/(2σ²)) = exp(−(x² + y² + z²)/(2σ²))`. -/
theorem section_4_2_window (σ : ℝ) (x : EuclideanPoint 3) :
    cliffordHermiteWindow σ x = Real.exp (-euclideanNormSq x / (2 * σ ^ 2)) ∧
      euclideanNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := sorry

/-- **[BDeSSqh, (5)]**, p. 7: `L(x) = W^σ(x)⁻¹ ∑_{p ∈ P} L(x) V^σ(x − p)` for an `ℍ`-valued signal. -/
theorem equation_5 {σ : ℝ} {P : Set (EuclideanPoint 3)} (L : EuclideanPoint 3 → Quaternion ℝ)
    {x : EuclideanPoint 3} (hW : cliffordHermiteWeight σ P x ≠ 0) :
    L x = (cliffordHermiteWeight σ P x)⁻¹ •
      ∑' p : P, cliffordHermiteWindow σ (x - (p : EuclideanPoint 3)) • L x := sorry

/-- **[BDeSSqh, §4.2]**, p. 7: "the positive scalar-valued weight function" `W^σ`. -/
theorem section_4_2_weight_pos {σ : ℝ} {P : Set (EuclideanPoint 3)} (hP : P.Nonempty)
    {x : EuclideanPoint 3}
    (hs : Summable fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint 3))) :
    0 < cliffordHermiteWeight σ P x := sorry

/-- **[BDeSSqh, §4.2]**, p. 7: `∫ H̄_n(√2x/σ) H_{n'}(√2x/σ) (V^σ(x))² dV(x) = σ³/2^{3/2} γ_n δ_{n,n'}`. -/
theorem section_4_2_orthogonality {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    ∫ x : EuclideanPoint 3, cliffordHermiteWindow σ x ^ 2 •
        (star (quaternionHermite n ((√2 / σ) • x)) * quaternionHermite n' ((√2 / σ) • x)) =
      if n = n' then
        ((σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0 : ℝ) : Quaternion ℝ)
      else 0 := sorry

/-- **[BDeSSqh, §4.2]**, p. 7: the `K_n^σ = V^σ H_n(√2 ·/σ)` are scalar valued for even `n`. -/
theorem section_4_2_function_even (σ : ℝ) {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    ∃ r : ℝ, quaternionHermiteFunction σ n x = r := sorry

/-- **[BDeSSqh, §4.2]**, p. 7: the `K_n^σ` are `ℍ^{(p)}`-valued for odd `n`. -/
theorem section_4_2_function_odd (σ : ℝ) {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    (quaternionHermiteFunction σ n x).re = 0 := sorry

/-- **[BDeSSqh, §4.2]**, p. 7: `∫ K̄_n^σ(x) K_{n'}^σ(x) dV(x) = σ³/2^{3/2} γ_n δ_{n,n'}`. -/
theorem section_4_2_function_orthogonality {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    ∫ x : EuclideanPoint 3, star (quaternionHermiteFunction σ n x) * quaternionHermiteFunction σ n' x =
      if n = n' then
        ((σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0 : ℝ) : Quaternion ℝ)
      else 0 := sorry

/-- **[BDeSSqh, §4.2, (6)]**, p. 7, as printed — refuted: "under very general conditions"
`V^σ(x − p) L(x) = ∑_j L_j^σ(p) K̄_j^σ(x − p)` fails already for real Schwartz signals
(witness `x y e^{−|x|²/2}`, `p = 0`). -/
theorem equation_6_printed (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint 3 → Quaternion ℝ,
      (∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ,
        ∀ x, L x = (f ((euclideanSpaceEquiv 3).symm x) : Quaternion ℝ)) →
      ∀ p x : EuclideanPoint 3,
        cliffordHermiteWindow σ (x - p) • L x =
          ∑' j, quaternionHermiteCoeff σ L j p * star (quaternionHermiteFunction σ j (x - p)) := sorry

/-- **[BDeSSqh, §4.2, (6)]**, p. 8, corrected ("Here we have put"): the coefficients of a finite
expansion `V^σ(x − p) L(x) = ∑_{j ∈ I} a_j K̄_j^σ(x − p)` of the localized `ℍ`-valued signal are the
`L_j^σ(p)`. -/
theorem equation_6_coefficients {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint 3 → Quaternion ℝ}
    {p : EuclideanPoint 3} (I : Finset ℕ) (a : ℕ → Quaternion ℝ)
    (h : ∀ x, cliffordHermiteWindow σ (x - p) • L x =
      ∑ j ∈ I, a j * star (quaternionHermiteFunction σ j (x - p)))
    {n : ℕ} (hn : n ∈ I) :
    a n = quaternionHermiteCoeff σ L n p := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: `L_n^σ(p) = 2^{3/2}/(σ³γ_n) ∫ L(x) H_n(√2(x − p)/σ) (V^σ(x − p))² dV(x)
= 2^{3/2}/(σ³γ_n) ∫ L(x) K_n^σ(x − p) V^σ(x − p) dV(x)`. -/
theorem section_4_2_coefficients (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p =
      (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ x, cliffordHermiteWindow σ (x - p) • (L x * quaternionHermiteFunction σ n (x - p)) := sorry

/-- **[BDeSSqh, §4.2 and (10)]**, pp. 8, 14, as printed — refuted on every lattice `Tℤ³`:
`L(x) = ∑_j ∑_{p ∈ P} L_j^σ(p) Q_j^σ(x − p)` fails for `sin(2πx/T) sin(2πy/T)`. -/
theorem equation_10_printed {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint 3 → Quaternion ℝ, ∀ x : EuclideanPoint 3,
      L x = ∑' j, ∑' p : cliffordHermiteLattice (m := 3) T,
        quaternionHermiteCoeff σ L j p *
          quaternionHermitePattern σ (cliffordHermiteLattice T) j (x - (p : EuclideanPoint 3)) := sorry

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
        quaternionHermitePattern σ P j (x - (p : EuclideanPoint 3))) (L x) := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: `Q_j^σ(x) = K̄_j^σ(x)/W^σ(x) = H̄_j(√2x/σ) V^σ(x)/W^σ(x)`. -/
theorem section_4_2_pattern (σ : ℝ) (P : Set (EuclideanPoint 3)) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermitePattern σ P n x =
      (cliffordHermiteWindow σ x / cliffordHermiteWeight σ P x) • star (quaternionHermite n ((√2 / σ) • x)) := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: the coefficients are the convolution of the signal with the filter
functions, `L_n^σ(p) = ∫ L(x) D_n^σ(p − x) dV(x)`. -/
theorem section_4_2_convolution (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p = ∫ x, L x * quaternionHermiteFilter σ n (p - x) := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: `D_n^σ(x) = (−1)ⁿ 2^{3/2}/(σ³γ_n) H_n(√2x/σ) exp(−|x|²/σ²)`. -/
theorem section_4_2_filter (σ : ℝ) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ n x =
      ((-1) ^ n * 2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0) *
        Real.exp (-euclideanNormSq x / σ ^ 2)) • quaternionHermite n ((√2 / σ) • x) := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: `D_n^σ(x) = 2^{(3−n)/2} σ^{n−3}/γ_n ∂ⁿ exp(−|x|²/σ²)`. -/
theorem section_4_2_filter_derivative {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ n x =
      (2 ^ ((3 - (n : ℝ)) / 2) * σ ^ ((n : ℝ) - 3) / cliffordHermiteTransformConst 3 n 0) •
        spaceQuaternionDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • (1 : Quaternion ℝ)) x := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: `D̂_n^σ(u) = (iσ)ⁿ/(γ_n 2^{n/2}) (2π)^{3/2} ξⁿ ρⁿ exp(−σ²ρ²/4)`,
`u = ρ ξ`, `ξ ∈ S²`. -/
theorem section_4_2_filter_fourier {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (ρ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    quaternionFourier (quaternionHermiteFilter σ n) (ρ • ξ) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst 3 n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((2 * π) ^ ((3 : ℝ) / 2) : ℝ) * ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) •
        quaternionToComplex (pureQuaternion (WithLp.ofLp ξ) ^ n) := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: for a real-valued signal the coefficients are scalar for even `n` … -/
theorem section_4_2_real_signal_even (σ : ℝ) (L : EuclideanPoint 3 → ℝ) {n : ℕ} (hn : Even n)
    (p : EuclideanPoint 3) : ∃ r : ℝ, quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) n p = r := sorry

/-- **[BDeSSqh, §4.2]**, p. 8: … and `ℍ^{(p)}`-valued for odd `n`. -/
theorem section_4_2_real_signal_odd (σ : ℝ) (L : EuclideanPoint 3 → ℝ) {n : ℕ} (hn : Odd n)
    (p : EuclideanPoint 3) : (quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) n p).re = 0 := sorry

end

/-! ## §4.3: analysis of a pure quaternion-valued signal -/

section

open Matrix

/-- **[BDeSSqh, §4.3]**, p. 9: `H_{2N+1}(x) = B_N(|x|) x`, `B_N` a scalar polynomial of degree `N`
in `|x|²`. -/
theorem section_4_3_odd_hermite (N : ℕ) :
    (quaternionHermiteOddPoly N).natDegree = N ∧ ∀ x : EuclideanPoint 3,
      quaternionHermite (2 * N + 1) x = (quaternionHermiteOddPoly N).eval (euclideanNormSq x) • pureQuaternion x := sorry

/-- **[BDeSSqh, §4.3]**, p. 9: `D_{2N+1}^σ(x) = −2^{3/2}/(σ³γ_{2N+1}) H_{2N+1}(√2x/σ) exp(−|x|²/σ²)
= −4/(σ⁴γ_{2N+1}) exp(−|x|²/σ²) B_N(√2|x|/σ) x`. -/
theorem section_4_3_odd_filter {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ (2 * N + 1) x =
        (-(2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) *
          Real.exp (-euclideanNormSq x / σ ^ 2)) • quaternionHermite (2 * N + 1) ((√2 / σ) • x) ∧
      quaternionHermiteFilter σ (2 * N + 1) x =
        (-(4 / (σ ^ 4 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) * Real.exp (-euclideanNormSq x / σ ^ 2) *
          (quaternionHermiteOddPoly N).eval (euclideanNormSq ((√2 / σ) • x))) • pureQuaternion x := sorry

/-- **[BDeSSqh, §4.3]**, p. 9: `D_{2N+1}^σ(x) = D̃_{2N+1}^σ(x) x`, the scalar factor depending on
`|x|²`. -/
theorem section_4_3_odd_filter_factor {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ (2 * N + 1) x =
      quaternionHermiteOddFilterFactor σ N (euclideanNormSq x) • pureQuaternion x := sorry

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
          pureQuaternion (crossProduct (l x) (p - x)) := sorry

/-- **[BDeSSqh, §4.3]**, p. 9: "in the integral defining the scalar part there are no contributions
in the direction orthogonal to the signal, whereas in the integral defining the pure quaternion part
there are no contributions in the direction of the signal itself". -/
theorem section_4_3_directions (L w : EuclideanPoint 3) :
    L ⬝ᵥ w = L ⬝ᵥ ((L ⬝ᵥ w / L ⬝ᵥ L) • L) ∧
      crossProduct L w = crossProduct L (w - (L ⬝ᵥ w / L ⬝ᵥ L) • L) := sorry

/-- **[BDeSSqh, §4.3]**, p. 9: the coefficients of even order of an `ℍ^{(p)}`-valued signal are
`ℍ^{(p)}`-valued. -/
theorem section_4_3_even_pure (σ : ℝ) {L : EuclideanPoint 3 → Quaternion ℝ} (hL : ∀ x, (L x).re = 0)
    {n : ℕ} (hn : Even n) (p : EuclideanPoint 3) : (quaternionHermiteCoeff σ L n p).re = 0 := sorry

end

/-! ## §5.1: the one-dimensional continuous wavelet transform -/

section

open MeasureTheory Filter Set Topology ClassicalAnalysis

/-- **[BDeSSqh, §5.1]**, p. 10: the one-dimensional CWT
`L(x) → L(a, b) = ∫_{−∞}^{+∞} \overline{g^{a,b}}(x) L(x) dx`. -/
theorem section_5_1_cwt (g L : ℝ → ℂ) (a b : ℝ) :
    continuousWaveletTransform g L a b =
      ∫ x, (starRingEnd ℂ) (waveletDilateTranslate g a b x) * L x := sorry

/-- **[BDeSSqh, §5.1]**, p. 10: the dilate translate
`g^{a,b}(x) = (1/√a) g((x − b)/a)`, `a > 0`, `b ∈ ℝ`. -/
theorem section_5_1_dilate_translate (g : ℝ → ℂ) (a b x : ℝ) :
    waveletDilateTranslate g a b x = ((√a)⁻¹ : ℝ) • g ((x - b) / a) := sorry

/-- **[BDeSSqh, §5.1]**, p. 10: the admissibility constant
`C_g := ∫_{−∞}^{+∞} |ĝ(ξ)|²/|ξ| dξ`, `ĝ(ξ) = ∫ e^{−iξx} g(x) dx`. -/
theorem section_5_1_admissibility_const (g : ℝ → ℂ) :
    waveletAdmissibilityConst g =
      ∫ ξ : ℝ, ‖∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * g x‖ ^ 2 / |ξ| := sorry

/-- **[BDeSSqh, §5.1]**, p. 10: "In the case where `g` is also `L₁`, this admissibility
condition implies that `g` has mean value zero". -/
theorem section_5_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) :
    ∫ x, g x = 0 := sorry

/-- **[BDeSSqh, §5.1]**, p. 10: "… is oscillating" (for real `g`, not a.e. zero: it takes
positive values and negative values on sets of positive measure). -/
theorem section_5_1_oscillating {g : ℝ → ℝ} (hg : Integrable g)
    (hC : WaveletAdmissible fun x => (g x : ℂ)) (hne : ¬ g =ᵐ[volume] 0) :
    0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} := sorry

/-- **[BDeSSqh, §5.1]**, p. 10: "… and decays to zero at infinity" (in the `L¹` sense,
`∫_{|x|>R} |g| → 0`; true for every `g ∈ L¹`). -/
theorem section_5_1_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) := sorry

end

/-! ## §5.2: the `ℍ`-Hermite wavelets -/

section

open Real MeasureTheory SchwartzMap ClassicalAnalysis
open scoped RealInnerProductSpace

/-- **[BDeSSqh, §5.2]**, p. 10: "The orthogonality relation (4) implies that for `n > 0`
`∫_{ℝ³} exp(−|x|²/2) H_n(x) dV(x) = 0`." -/
theorem section_5_2_integral_eq_zero {n : ℕ} (hn : 0 < n) :
    ∫ x, Real.exp (-euclideanNormSq x / 2) • quaternionHermite n x = 0 := sorry

/-- **[BDeSSqh, §5.2]**, p. 11: `ψ_n(x) = exp(−|x|²/2) H_n(x) = (−1)ⁿ ∂ⁿ exp(−|x|²/2)`. -/
theorem section_5_2_wavelet_eq (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteWavelet n x =
      ((-1 : ℝ) ^ n) • spaceQuaternionDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : Quaternion ℝ)) x := sorry

/-- **[BDeSSqh, §5.2]**, p. 11: "the `L₁ ∩ L₂`-functions `ψ_n`", `L₁`. -/
theorem section_5_2_integrable (n : ℕ) : Integrable (quaternionHermiteWavelet n) := sorry

/-- **[BDeSSqh, §5.2]**, p. 11: "the `L₁ ∩ L₂`-functions `ψ_n`", `L₂`. -/
theorem section_5_2_memLp_two (n : ℕ) : MemLp (quaternionHermiteWavelet n) 2 := sorry

/-- **[BDeSSqh, §5.2]**, p. 11: "The `ℍ`-Hermite wavelets are alternatively scalar- or
`ℍ^{(p)}`-valued", scalar for even `n`. -/
theorem section_5_2_scalar_of_even {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    quaternionHermiteWavelet n x = ((quaternionHermiteWavelet n x).re : Quaternion ℝ) := sorry

/-- **[BDeSSqh, §5.2]**, p. 11: "… alternatively scalar- or `ℍ^{(p)}`-valued", `ℍ^{(p)}`-valued for
odd `n`. -/
theorem section_5_2_pure_of_odd {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    (quaternionHermiteWavelet n x).re = 0 := sorry

/-- **[BDeSSqh, §5.2]**, p. 11: `ψ̂_n(u) = (2π)^{3/2} (−i)ⁿ uⁿ exp(−|u|²/2)`. -/
theorem section_5_2_fourier (n : ℕ) (u : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier (quaternionHermiteWavelet n) u =
      (((2 * π) ^ ((3 : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        quaternionToComplex (pureQuaternion (WithLp.ofLp u) ^ n) := sorry

/-- **[BDeSSqh, §5.2]**, p. 11: "`ψ_n` has vanishing moments up to order `n − 1`:
`∫_{ℝ³} xʲ ψ_n(x) dV(x) = 0; j = 0, …, n − 1`." -/
theorem section_5_2_moments {n j : ℕ} (hj : j < n) :
    ∫ x, pureQuaternion x ^ j * quaternionHermiteWavelet n x = 0 := sorry

end

/-! ## §5.3: the `ℍ`-Hermite continuous wavelet transform -/

section

open Real MeasureTheory SchwartzMap ClassicalAnalysis FourierTransform
open scoped RealInnerProductSpace

/-- **[BDeSSqh, §5.3]**, p. 11: `ψ_n^{a,b}(x) = a^{−3/2} ψ_n((x − b)/a)`. -/
theorem section_5_3_family (n : ℕ) (a : ℝ) (b x : EuclideanPoint 3) :
    quaternionHermiteWaveletFamily n a b x = (a ^ (-(3 : ℝ) / 2)) • quaternionHermiteWavelet n (a⁻¹ • (x - b)) := sorry

/-- **[BDeSSqh, §5.3]**, p. 11: `ψ̂_n^{a,b}(u) = a^{3/2} exp(−i⟨b, u⟩) ψ̂_n(a u)`. -/
theorem section_5_3_family_fourier (n : ℕ) {a : ℝ} (ha : 0 < a) (b : EuclideanPoint 3)
    (u : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier (quaternionHermiteWaveletFamily n a b) u =
      ((a ^ ((3 : ℝ) / 2) : ℝ) * Complex.exp (-(Complex.I * (⟪WithLp.toLp 2 b, u⟫ : ℝ)))) •
        quaternionFourier (quaternionHermiteWavelet n) (a • u) := sorry

/-- **[BDeSSqh, (7)]**, p. 12, first line: `F_n(a, b) = ∫ \overline{ψ_n^{a,b}}(x) F(x) dV(x)`. -/
theorem equation_7_def (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    quaternionHermiteCWT F n a b = ∫ x, star (quaternionHermiteWaveletFamily n a b x) * F x := sorry

/-- **[BDeSSqh, (7)]**, p. 12, second line:
`F_n(a, b) = a^{−3/2} ∫ exp(−|x − b|²/(2a²)) \overline{H_n}((x − b)/a) F(x) dV(x)`. -/
theorem equation_7 (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    quaternionHermiteCWT F n a b =
      (a ^ (-(3 : ℝ) / 2)) • ∫ x, Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2)) •
        (star (quaternionHermite n (a⁻¹ • (x - b))) * F x) := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: `F_n(a, b) = (2π)^{−3} ∫ \overline{ψ̂_n^{a,b}}(u) F̂(u) dV(u)`, for an
`ℍ`-valued Schwartz signal `F`. -/
theorem section_5_3_fourier_first {n : ℕ} {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x))
    (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      ((((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume fun u =>
        quaternionConjC (quaternionFourier (quaternionHermiteWaveletFamily n a b) u) * quaternionFourier F u := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: `F_n(a, b) = a^{3/2}/(2π)³ ∫ exp(i⟨b, u⟩) \overline{ψ̂_n}(a u) F̂(u) dV(u)`. -/
theorem section_5_3_fourier_second {n : ℕ} {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x))
    (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      (((a ^ ((3 : ℝ) / 2) / (2 * π) ^ 3 : ℝ)) : ℂ) • quaternionIntegralC volume fun u =>
        Complex.exp (Complex.I * (⟪WithLp.toLp 2 b, u⟫ : ℝ)) •
          (quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u) := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: `F_n(a, b) = a^{3/2}/(2π)³ (\overline{ψ̂_n}(a u) F̂(u))^(−b)`. -/
theorem section_5_3_fourier_third {n : ℕ} {a : ℝ} (ha : 0 < a) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x))
    (b : EuclideanPoint 3) :
    quaternionToComplex (quaternionHermiteCWT F n a b) =
      (((a ^ ((3 : ℝ) / 2) / (2 * π) ^ 3 : ℝ)) : ℂ) • quaternionFourierC (fun u =>
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier F u)
          (-WithLp.toLp 2 b) := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: "the `ℍ`-Hermite CWT will map `L₂(ℝ³)` into a weighted `L₂`-space on
`ℝ₊ × ℝ³`", and p. 13: "maps `L₂(ℝ³)` into `L₂(ℝ₊ × ℝ³, C_n^{−1} a^{−4})`". -/
theorem section_5_3_maps_into {n : ℕ} (hn : 1 ≤ n) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    Integrable (fun p : ℝ × EuclideanPoint 3 => (p.1 ^ 4)⁻¹ * ‖quaternionHermiteCWT F n p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioi 0)).prod volume) := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: the inner product
`[F_n, G_n] = C_n^{−1} ∫_{ℝ³} ∫₀^{+∞} \overline{F_n(a, b)} G_n(a, b) da/a⁴ dV(b)`. -/
theorem section_5_3_inner (F G : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) :
    quaternionHermiteCWTInner F G n =
      (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ),
        (a ^ 4)⁻¹ • (star (quaternionHermiteCWT F n a b) * quaternionHermiteCWT G n a b) := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: the Parseval formula `⟨F, G⟩ = [F_n, G_n]`, `⟨F, G⟩ = ∫ F̄ G`. -/
theorem section_5_3_parseval {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionHermiteCWTInner F G n = ∫ x, star (F x) * G x := sorry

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
              (-WithLp.toLp 2 b)) := sorry

/-- **[BDeSSqh, §5.3]**, p. 12, the second line of the chain:
`[F_n, G_n] = C_n^{−1}/(2π)³ ∫_{ℝ³} ∫₀^{+∞} \overline{F̂(u)} ψ̂_n(a u) \overline{ψ̂_n}(a u) Ĝ(u) da/a dV(u)`. -/
theorem section_5_3_parseval_chain_second {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
      (((cliffordHermiteAdmissibility 3 n)⁻¹ / (2 * π) ^ 3 : ℝ) : ℂ) • quaternionIntegralC volume fun u =>
        quaternionIntegralC (volume.restrict (Set.Ioi 0)) fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
          (quaternionConjC (quaternionFourier F u) * quaternionFourier (quaternionHermiteWavelet n) (a • u) *
            quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)) * quaternionFourier G u) := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: "If we put `∫₀^{+∞} ψ̂_n(a u) \overline{ψ̂_n}(a u) da/a = C_n`", true for
every `u ≠ 0` with the `C_n` of p. 13. -/
theorem section_5_3_admissibility {n : ℕ} (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    quaternionIntegralC (volume.restrict (Set.Ioi 0)) (fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) •
        (quaternionFourier (quaternionHermiteWavelet n) (a • u) *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (a • u)))) =
      ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • 1 := sorry

/-- **[BDeSSqh, §5.3]**, p. 12: "we get the desired result
`[F_n, G_n] = (2π)^{−3} ⟨F̂, Ĝ⟩ = ⟨F, G⟩`". -/
theorem section_5_3_parseval_fourier {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    quaternionToComplex (quaternionHermiteCWTInner F G n) =
        ((((2 * π) ^ 3)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume
          (fun u => quaternionConjC (quaternionFourier F u) * quaternionFourier G u) ∧
      quaternionHermiteCWTInner F G n = ∫ x, star (F x) * G x := sorry

/-- **[BDeSSqh, §5.3]**, p. 13: "the `ℍ`-Hermite CWT will be an isometry between two `L₂`-spaces":
`C_n^{−1} ∫_{ℝ³} ∫₀^{+∞} |F_n(a, b)|² da/a⁴ dV(b) = ∫ |F|²`. -/
theorem section_5_3_isometry {n : ℕ} (hn : 1 ≤ n) {F : EuclideanPoint 3 → Quaternion ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)) (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ *
        ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ * ‖quaternionHermiteCWT F n a b‖ ^ 2 =
      ∫ x, ‖F x‖ ^ 2 := sorry

/-- **[BDeSSqh, §5.3]**, p. 13: "`ψ̂_n(ξ) \overline{ψ̂_n}(ξ)` is `SO(3)`-invariant" (indeed `O(3)`). -/
theorem section_5_3_invariant (n : ℕ) (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    quaternionFourier (quaternionHermiteWavelet n) (A ξ) *
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (A ξ)) =
      quaternionFourier (quaternionHermiteWavelet n) ξ *
        quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) ξ) := sorry

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = ∫₀^{+∞} ψ̂_n(r ω) \overline{ψ̂_n}(r ω) dr/r`, `ω ∈ S²`. -/
theorem section_5_3_admissibility_const_first {n : ℕ} (hn : 1 ≤ n) {ω : EuclideanSpace ℝ (Fin 3)}
    (hω : ‖ω‖ = 1) :
    ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • (1 : Quaternion ℂ) =
      quaternionIntegralC (volume.restrict (Set.Ioi 0)) (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) •
        (quaternionFourier (quaternionHermiteWavelet n) (r • ω) *
          quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) (r • ω)))) := sorry

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = A_2^{−1} ∫_{ℝ³} ψ̂_n(ξ) \overline{ψ̂_n}(ξ)/|ξ|³ dV(ξ)`. -/
theorem section_5_3_admissibility_const_second (n : ℕ) :
    ((cliffordHermiteAdmissibility 3 n : ℝ) : ℂ) • (1 : Quaternion ℂ) =
      ((((sphereMeasure 3).real Set.univ)⁻¹ : ℝ) : ℂ) • quaternionIntegralC volume
        (fun ξ : EuclideanSpace ℝ (Fin 3) =>
          (((‖ξ‖ ^ 3)⁻¹ : ℝ) : ℂ) • (quaternionFourier (quaternionHermiteWavelet n) ξ *
            quaternionConjC (quaternionFourier (quaternionHermiteWavelet n) ξ))) := sorry

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = (2π)³/A_2 ∫_{ℝ³} |ξ|^{2n−3} exp(−|ξ|²) dV(ξ)`. -/
theorem section_5_3_admissibility_const_third {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility 3 n =
      (2 * π) ^ 3 / (sphereMeasure 3).real Set.univ *
        ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ ((2 * n : ℤ) - 3) * Real.exp (-‖ξ‖ ^ 2) := sorry

/-- **[BDeSSqh, §5.3]**, p. 13: `C_n = (2π)³ (n − 1)!/2 < +∞`. -/
theorem section_5_3_admissibility_const_value {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility 3 n = (2 * π) ^ 3 * (n - 1).factorial / 2 := sorry

/-- **[BDeSSqh, §5.3]**, p. 13: "but it is by no means a surjection onto this space". -/
theorem section_5_3_not_surjective (n : ℕ) :
    ∃ h : ℝ × EuclideanPoint 3 → Quaternion ℝ,
      Integrable (fun p => (p.1 ^ 4)⁻¹ * ‖h p‖ ^ 2) ((volume.restrict (Set.Ioi 0)).prod volume) ∧
      ∀ (F : EuclideanPoint 3 → Quaternion ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ)),
        (∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) →
        ¬ (fun p : ℝ × EuclideanPoint 3 => quaternionHermiteCWT F n p.1 p.2) =ᵐ[(volume.restrict (Set.Ioi 0)).prod
          volume] h := sorry

/-- **[BDeSSqh, (8)]**, p. 13, weak form: `F(x) = C_n^{−1} ∫_{ℝ³} ∫₀^{+∞} ψ_n^{a,b}(x) F_n(a, b) da/a⁴ dV(b)`
"to hold weakly in `L₂(ℝ³)`": paired with an `ℍ`-valued Schwartz `G`,
`C_n^{−1} ∫∫ ⟨G, ψ_n^{a,b}⟩ F_n(a, b) da/a⁴ dV(b) = ⟨G, F⟩`. -/
theorem equation_8 {n : ℕ} (hn : 1 ≤ n) {F G : EuclideanPoint 3 → Quaternion ℝ}
    (f g : 𝓢(EuclideanSpace ℝ (Fin 3), Quaternion ℝ))
    (hF : ∀ x, F x = f ((euclideanSpaceEquiv 3).symm x)) (hG : ∀ x, G x = g ((euclideanSpaceEquiv 3).symm x)) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ •
        ((∫ x, star (G x) * quaternionHermiteWaveletFamily n a b x) * quaternionHermiteCWT F n a b) =
      ∫ x, star (G x) * F x := sorry

/-- **[BDeSSqh, (8)]**, p. 13, second line:
`C_n^{−1} ∫∫ ψ_n^{a,b}(x) F_n(a, b) da/a⁴ dV(b) = [\overline{ψ_n^{a,b}}(x), F_n(a, b)]`. -/
theorem equation_8_bracket (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (x : EuclideanPoint 3) :
    (cliffordHermiteAdmissibility 3 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), (a ^ 4)⁻¹ •
        (quaternionHermiteWaveletFamily n a b x * quaternionHermiteCWT F n a b) =
      quaternionScaleInner n (fun a b => star (quaternionHermiteWaveletFamily n a b x)) (quaternionHermiteCWT F n) := sorry

end

/-! ## §6: comparison with the `ℍ`-Hermite CWT -/

section

/-- **[BDeSSqh, §6]**, p. 14: `L_n^σ(p) = ∫ L(x) D_n^σ(p − x) dV(x)
= 2^{3/2}/(σ³γ_n) ∫ L(x) H_n(√2(x − p)/σ) exp(−|x − p|²/σ²) dV(x)`. -/
theorem section_6_coefficients (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p = ∫ x, L x * quaternionHermiteFilter σ n (p - x) ∧
      quaternionHermiteCoeff σ L n p =
        (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
          ∫ x, Real.exp (-euclideanNormSq (x - p) / σ ^ 2) • (L x * quaternionHermite n ((√2 / σ) • (x - p))) := sorry

/-- **[BDeSSqh, (9)]**, p. 14, as printed — refuted: `exp(−|x − p|/(2μ²))`, the norm not squared,
fails for the constant signal `1`, `n = 0`, `p = 0` (its right side scales like `μ³`). -/
theorem equation_9_printed :
    ¬ ∀ μ : ℝ, 0 < μ → ∀ (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3),
      quaternionHermiteCoeff (√2 * μ) L n p =
        (1 / (μ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
          ∫ x, Real.exp (-euclideanNorm (x - p) / (2 * μ ^ 2)) • (L x * quaternionHermite n (μ⁻¹ • (x - p))) := sorry

/-- **[BDeSSqh, (9)]**, p. 14, corrected:
`L_n^{√2μ}(p) = 1/(μ³γ_n) ∫ L(x) H_n((x − p)/μ) exp(−|x − p|²/(2μ²)) dV(x)`. -/
theorem equation_9 {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3) :
    quaternionHermiteCoeff (√2 * μ) L n p =
      (1 / (μ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ x, Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) • (L x * quaternionHermite n (μ⁻¹ • (x - p))) := sorry

/-- **[BDeSSqh, §6]**, p. 14: "comparing (7) and (9)": `σ = √2μ` plays the role of the dilation `a`,
`p` that of the translation `b`, and the filters that of the wavelets:
`L_n^{√2μ}(p) = μ^{−3/2} γ_n^{−1} \overline{F_n(μ, p)}`, `F = L̄`. -/
theorem section_6_connection {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff (√2 * μ) L n p =
      (μ ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0)⁻¹ •
        star (quaternionHermiteCWT (fun x => star (L x)) n μ p) := sorry

end

/-! ## §7: benchmarking the `ℍ`-Hermite filter function `D_1^σ` -/

section

open Real MeasureTheory Filter Set Topology ClassicalAnalysis

/-- **[BDeSSqh, §7]**, p. 15: the filter function
`D_1^σ(x) = 2^{3/2}/(σ³γ_1) H_1(−√2 x/σ) e^{−|x|²/σ²} = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}`. -/
theorem section_7_filter_D1 (σ γ : ℝ) (x : EuclideanPoint 3) :
    (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) •
        quaternionHermite 1 (-((√2 / σ) • x)) =
      (4 / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) • -(σ⁻¹ • pureQuaternion x) := sorry

/-- **[BDeSSqh, §7]**, p. 15: `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dV(x)
= 4/(σ³γ_1) ∫ L(x) ((x − p)/σ) e^{−|x−p|²/σ²} dV(x)`. -/
theorem section_7_coefficient_L1 (σ γ : ℝ) (L : EuclideanPoint 3 → ℝ) (p : EuclideanPoint 3) :
    quaternionBenchmarkCoefficient σ γ L p =
      (4 / (σ ^ 3 * γ)) • ∫ x, (L x * rexp (-euclideanNormSq (x - p) / σ ^ 2)) •
        (σ⁻¹ • pureQuaternion (x - p)) := sorry

/-- **[BDeSSqh, §7]**, p. 15: "The `ℍ`-Hermite coefficients of the signal `L(x)` that
correspond with this filter function": the coefficient of order one of §4.2 is
`∫ L(x) D_1^σ(p − x) dV(x)` with `γ_1` the constant of §4.2. -/
theorem section_7_coefficient_L1_hermiteCoeff (σ : ℝ) (L : EuclideanPoint 3 → ℝ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) 1 p =
      quaternionBenchmarkCoefficient σ (cliffordHermiteTransformConst 3 1 0) L p := sorry

/-- **[BDeSSqh, §7]**, p. 15: the infinite rod `δ(y)δ(z)`,
`L_1^σ(p) = −4√π/(σ³γ_1) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e₂ + p_3e₁₂)`. -/
theorem section_7_infinite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionInfiniteRodCoefficient σ γ p =
      (-(4 * √π / (σ ^ 3 * γ)) * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
        (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) := sorry

/-- **[BDeSSqh, §7]**, p. 15: the infinite rod's coefficients "decay rapidly to zero for
`(p_2, p_3) → ∞`" (faster than any power, uniformly in `p_1`). -/
theorem section_7_infinite_rod_decay {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (k : ℕ) :
    Tendsto (fun p : EuclideanPoint 3 =>
        (p 1 ^ 2 + p 2 ^ 2) ^ k • quaternionInfiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanPoint 3 => p 1 ^ 2 + p 2 ^ 2) atTop) (𝓝 0) := sorry

/-- **[BDeSSqh, §7]**, p. 15: the infinite rod's coefficients "are zero in the sampling points on
the `x`-axis". -/
theorem section_7_infinite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {p : EuclideanPoint 3}
    (h₂ : p 1 = 0) (h₃ : p 2 = 0) : quaternionInfiniteRodCoefficient σ γ p = 0 := sorry

/-- **[BDeSSqh, §7]**, p. 15: the thin plate `δ(z)`,
`F_1^σ(p) = −4π/(σ²γ_1) e^{−p_3²/σ²} p_3 e₁₂`. -/
theorem section_7_thin_plate {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionThinPlateCoefficient σ γ p =
      (-(4 * π / (σ ^ 2 * γ)) * rexp (-p 2 ^ 2 / σ ^ 2) * p 2) • pureQuaternionUnit 2 := sorry

/-- **[BDeSSqh, §7]**, p. 16: the thin plate's coefficients "are zero in the sampling points of
the `(x, y)`-plane". -/
theorem section_7_thin_plate_plane {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {p : EuclideanPoint 3}
    (h : p 2 = 0) : quaternionThinPlateCoefficient σ γ p = 0 := sorry

/-- **[BDeSSqh, §7]**, p. 16: the thin plate's coefficients "vanish for `p_3 → ∞`". -/
theorem section_7_thin_plate_decay {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionThinPlateCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => |p 2|) atTop) (𝓝 0) := sorry

/-- **[BDeSSqh, §7]**, p. 16: the semi-infinite rod `δ(y)δ(z)Y(x)`,
`R_1^σ(p) = e₁ (2/(σ²γ_1) e^{−|p|²/σ²}) − 2√π/(σ³γ_1) (1 + erf(p_1/σ)) e^{−p_2²/σ²}
e^{−p_3²/σ²} (p_2e₂ + p_3e₁₂)`. -/
theorem section_7_semi_infinite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionSemiInfiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-euclideanNormSq p / σ ^ 2)) • pureQuaternionUnit 0 -
        (2 * √π / (σ ^ 3 * γ) * (1 + erf (p 0 / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) := sorry

/-- **[BDeSSqh, §7]**, p. 16: `erf(x) = 2/√π ∫_0^x e^{−t²} dt`. -/
theorem section_7_erf_def (x : ℝ) : erf x = 2 / √π * ∫ t in (0 : ℝ)..x, rexp (-t ^ 2) := sorry

/-- **[BDeSSqh, §7]**, p. 16: `R_1^σ(p_1e₁) = e₁ (2/(σ²γ_1) e^{−p_1²/σ²})`. -/
theorem section_7_semi_infinite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ t : ℝ) :
    quaternionSemiInfiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * rexp (-t ^ 2 / σ ^ 2)) • pureQuaternionUnit 0 := sorry

/-- **[BDeSSqh, §7]**, p. 16: "These coefficients have an extreme value at the origin." -/
theorem section_7_semi_infinite_rod_extreme {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    IsMaxOn (fun t : ℝ => (quaternionSemiInfiniteRodCoefficient σ γ
      (t • standardBasisVector 0)).imI) univ 0 := sorry

/-- **[BDeSSqh, §7]**, p. 16: "for `p_1 → −∞`, independently of `p_2` and `p_3`, the
coefficients vanish". -/
theorem section_7_semi_infinite_rod_atBot {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionSemiInfiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atBot) (𝓝 0) := sorry

/-- **[BDeSSqh, §7]**, p. 16: "for `p_1 → +∞` they become perpendicular to the `x`-axis": they
approach the infinite rod's coefficients, uniformly in `(p_2, p_3)`. -/
theorem section_7_semi_infinite_rod_atTop {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => quaternionSemiInfiniteRodCoefficient σ γ p -
        quaternionInfiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) := sorry

/-- **[BDeSSqh, §7]**, p. 16: the `e₁`-component vanishes for `p_1 → +∞`. -/
theorem section_7_semi_infinite_rod_atTop_e1 {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => (quaternionSemiInfiniteRodCoefficient σ γ p).imI)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) := sorry

/-- **[BDeSSqh, §7]**, p. 16: the finite rod `δ(y)δ(z)χ_{[−1,1]}(x)`,
`T_1^σ(p) = e₁ 2/(σ²γ_1) e^{−(p_2²+p_3²)/σ²} (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})
− (p_2e₂ + p_3e₁₂) 2√π/(σ³γ_1) (erf((1+p_1)/σ) − erf((p_1−1)/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²}`. -/
theorem section_7_finite_rod {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionFiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) *
          (rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2))) • pureQuaternionUnit 0 -
        (2 * √π / (σ ^ 3 * γ) * (erf ((1 + p 0) / σ) - erf ((p 0 - 1) / σ)) *
          rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
          (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) := sorry

/-- **[BDeSSqh, §7]**, p. 17: the finite rod's coefficients vanish, independently from `p_2`
and `p_3`, for `p_1 → +∞`. -/
theorem section_7_finite_rod_atTop {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionFiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) := sorry

/-- **[BDeSSqh, §7]**, p. 17: the finite rod's coefficients vanish, independently from `p_2`
and `p_3`, for `p_1 → −∞`. -/
theorem section_7_finite_rod_atBot {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionFiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atBot) (𝓝 0) := sorry

/-- **[BDeSSqh, §7]**, p. 17:
`T_1^σ(p_1e₁) = e₁ 2/(σ²γ_1) (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})`. -/
theorem section_7_finite_rod_axis {σ : ℝ} (hσ : 0 < σ) (γ t : ℝ) :
    quaternionFiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * (rexp (-(1 + t) ^ 2 / σ ^ 2) - rexp (-(1 - t) ^ 2 / σ ^ 2))) •
        pureQuaternionUnit 0 := sorry

/-- **[BDeSSqh, §7]**, p. 17, as printed, **refuted**: "They achieve a maximum value for
`p_1 = 1` and a minimum value for `p_1 = −1`" — false for every `σ > 0`, `γ_1 > 0` (the
`e₁`-component at `1` is `2/(σ²γ_1)(e^{−4/σ²} − 1) < 0 <` the one at `−1`). -/
theorem section_7_finite_rod_extrema_printed {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    ¬ (IsMaxOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ 1 ∧
      IsMinOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (-1)) := sorry

/-- **[BDeSSqh, §7]**, p. 17, corrected: the maximum is at `p_1 = −(1 + s*)`, just left of
`−1`, and the minimum at `p_1 = 1 + s*`, `s* > 0` the root of
`s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}`. -/
theorem section_7_finite_rod_extrema {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {s : ℝ} (hs0 : 0 < s)
    (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) :
    IsMaxOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (-(1 + s)) ∧
      IsMinOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (1 + s) := sorry

/-- **[BDeSSqh, §7]**, p. 17, corrected: the root `s*` exists and is unique. -/
theorem section_7_finite_rod_root {σ : ℝ} (hσ : 0 < σ) :
    ∃! s, 0 < s ∧ s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2) := sorry

/-- **[BDeSSqh, §7]**, p. 17, corrected: the maximum point tends to `−1` as `σ → 0⁺`. -/
theorem section_7_finite_rod_max_near {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ q, IsMaxOn (finiteRodProfile σ) univ q → |q + 1| < ε := sorry

end

end CliffordAnalysis.Comparator.BDeSSqh
