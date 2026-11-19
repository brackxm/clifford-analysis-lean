/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.QuaternionHermiteWavelet
public import CliffordAnalysis.Spherical.CliffordHermiteTransformExpansion
public import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion
public import CliffordAnalysis.Smooth.GaussianDifferentialOperators
public import ClassicalAnalysis.Calculus.QuaternionIntegral

/-!
# The `ℍ`-Hermite transform

[BDeSSqh, §§3–4, 6]: quaternionic analysis in `ℝ³`, the `ℍ`-Hermite polynomials, the `ℍ`-Hermite
transform of an `ℍ`-valued signal, its pure quaternion-valued case, and the comparison with the
`ℍ`-Hermite CWT through `σ = √2μ`.  The deep facts (orthogonality, the derivative form of the filters)
are transported from [BDeSS03] by `φ : Cl_{0,3} → ℍ` (`Spherical/QuaternionHermite.lean`); the
algebra of `ℍ` and the integrand identities are proved directly.

## Main results

* `pureQuaternionUnit_mul_table`, `pureQuaternion_mul_pureQuaternion` (3), `re_star_pureQuaternion_mul`,
  `pureQuaternion_mul_eq_cross`, `pureQuaternion_sq`, `pureQuaternion_inv` — the quaternion algebra of
  `ℝ³`; `spaceQuaternionDirac_spaceQuaternionDirac` — `∂² = −Δ`;
  `spaceQuaternionDirac_eqOn_zero_iff_riesz` — monogenicity is the Riesz system;
* `quaternionHermite_succ` (the recurrence), `quaternionHermite_le_four`, `exists_sphericalCoordinates`,
  `natDegree_hermiteRadial_three`, `quaternionHermite_eq_coe_of_even`, `quaternionHermite_eq_smul_of_odd`,
  `integral_exp_smul_star_quaternionHermite_mul` — **the orthogonality relation (4)**;
* `eq_cliffordHermiteWeight_inv_smul_tsum` (5), `integral_window_sq_smul_star_quaternionHermite_mul`,
  `integral_star_quaternionHermiteFunction_mul`, `eq_quaternionHermiteCoeff_of_eq_sum` (the corrected
  (6)), `quaternionHermiteCoeff_eq_integral_filter`, `quaternionHermiteFilter_eq`,
  `quaternionHermiteFilter_eq_iterate_spaceQuaternionDirac`, `quaternionFourier_quaternionHermiteFilter`;
* `not_forall_quaternionHermiteLocalizedExpansion_printed`, `not_forall_quaternionHermitePatternExpansion_printed`
  — **(6) and (10) are false as printed**; `hasSum_quaternionHermiteCoeff_mul_pattern` — the corrected (10);
* `quaternionHermite_two_mul_add_one`, `quaternionHermiteFilter_eq_factor_smul`,
  `quaternionHermiteCoeff_two_mul_add_one_split` — a pure quaternion signal, with
  `dotProduct_crossProduct_projection` (`Euclidean/VectorAlgebraThree.lean`);
* `quaternionHermiteCoeff_sqrt_two_mul` — (9); `not_forall_quaternionHermiteCoeff_sqrt_two_mul_printed` —
  **(9) as printed, with `|x − p|` not squared, is false**;
  `quaternionHermiteCoeff_sqrt_two_mul_eq_star_quaternionHermiteCWT` — the connection with the CWT.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Matrix

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ι₃" => CliffordAlgebra.ι (euclideanQuadraticForm 3)

/-! ## Quaternionic analysis in `ℝ³` -/

/-- The multiplication table of `ℍ = span(1, e₁, e₂, e₁₂)`: `e₁² = e₂² = e₁₂² = −1`,
`e₁e₂ = e₁₂ = −e₂e₁`, `e₂e₁₂ = e₁ = −e₁₂e₂`, `e₁₂e₁ = e₂ = −e₁e₁₂`. -/
theorem pureQuaternionUnit_mul_table :
    pureQuaternionUnit 0 * pureQuaternionUnit 0 = -1 ∧ pureQuaternionUnit 1 * pureQuaternionUnit 1 = -1 ∧
      pureQuaternionUnit 2 * pureQuaternionUnit 2 = -1 ∧
      pureQuaternionUnit 0 * pureQuaternionUnit 1 = pureQuaternionUnit 2 ∧
      pureQuaternionUnit 2 = -(pureQuaternionUnit 1 * pureQuaternionUnit 0) ∧
      pureQuaternionUnit 1 * pureQuaternionUnit 2 = pureQuaternionUnit 0 ∧
      pureQuaternionUnit 0 = -(pureQuaternionUnit 2 * pureQuaternionUnit 1) ∧
      pureQuaternionUnit 2 * pureQuaternionUnit 0 = pureQuaternionUnit 1 ∧
      pureQuaternionUnit 1 = -(pureQuaternionUnit 0 * pureQuaternionUnit 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [pureQuaternionUnit, pureQuaternion]

/-- The conjugation negates the units: `ē₁ = −e₁`, `ē₂ = −e₂`, `ē₁₂ = −e₁₂`. -/
theorem star_pureQuaternionUnit (j : Fin 3) : star (pureQuaternionUnit j) = -pureQuaternionUnit j :=
  star_pureQuaternion _

/-- `x = x e₁ + y e₂ + z e₁₂`: the embedding of `ℝ³` in the pure quaternions. -/
theorem pureQuaternion_eq_sum (x : EuclideanPoint 3) :
    pureQuaternion x = x 0 • pureQuaternionUnit 0 + x 1 • pureQuaternionUnit 1 + x 2 • pureQuaternionUnit 2 := by
  ext <;> simp [pureQuaternionUnit, pureQuaternion]

/-- **The product of two pure quaternions** (3): `x x' = −xx' − yy' − zz' + (yz' − y'z)e₁
+ (x'z − xz')e₂ + (xy' − x'y)e₁₂`. -/
theorem pureQuaternion_mul_pureQuaternion (x x' : EuclideanPoint 3) :
    pureQuaternion x * pureQuaternion x' =
      ⟨-(x 0 * x' 0) - x 1 * x' 1 - x 2 * x' 2, x 1 * x' 2 - x' 1 * x 2, x' 0 * x 2 - x 0 * x' 2,
        x 0 * x' 1 - x' 0 * x 1⟩ := by
  ext <;> simp [pureQuaternion] <;> ring

/-- **The scalar product**: `⟨x, x'⟩ = Re(x̄ x') = xx' + yy' + zz'`. -/
theorem re_star_pureQuaternion_mul (x x' : EuclideanPoint 3) :
    (star (pureQuaternion x) * pureQuaternion x').re = x ⬝ᵥ x' := by
  simp [pureQuaternion, dotProduct, Fin.sum_univ_three]

/-- **`x x' = −⟨x, x'⟩ + x × x'`**, the cross product `x × x'`. -/
theorem pureQuaternion_mul_eq_cross (x x' : EuclideanPoint 3) :
    pureQuaternion x * pureQuaternion x' =
      -((x ⬝ᵥ x' : ℝ) : Quaternion ℝ) + pureQuaternion (crossProduct x x') := by
  ext <;> simp [pureQuaternion, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **`x² = −x̄ x = −⟨x, x⟩ = −|x|²`**. -/
theorem pureQuaternion_sq (x : EuclideanPoint 3) :
    pureQuaternion x ^ 2 = -(star (pureQuaternion x) * pureQuaternion x) ∧
      pureQuaternion x ^ 2 = -((x ⬝ᵥ x : ℝ) : Quaternion ℝ) ∧
      pureQuaternion x ^ 2 = -((euclideanNormSq x : ℝ) : Quaternion ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    ext <;> simp [sq, pureQuaternion, dotProduct, euclideanNormSq, Fin.sum_univ_three] <;> ring

/-- **The inverse of a nonzero pure quaternion**: `x⁻¹ = x̄/|x|²`. -/
theorem pureQuaternion_inv {x : EuclideanPoint 3} (hx : x ≠ 0) :
    (pureQuaternion x)⁻¹ = (euclideanNormSq x)⁻¹ • star (pureQuaternion x) := by
  have h : (euclideanNormSq x) ≠ 0 := (euclideanNormSq_pos hx).ne'
  have hq : pureQuaternion x * ((euclideanNormSq x)⁻¹ • star (pureQuaternion x)) = 1 := by
    rw [mul_smul_comm, star_pureQuaternion, mul_neg, ← sq, (pureQuaternion_sq x).2.2, neg_neg,
      ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul, inv_mul_cancel₀ h, Quaternion.coe_one]
  exact (eq_inv_of_mul_eq_one_right hq).symm

/-- The partial derivatives of a `C²` function are `C¹`, and are the Fréchet derivatives. -/
theorem spaceQuaternionPartial_eq_fderiv_fun (j : Fin 3) {F : EuclideanPoint 3 → Quaternion ℝ}
    (hF : Differentiable ℝ F) :
    spaceQuaternionPartial j F = fun y => fderiv ℝ F y (Pi.single j 1) :=
  funext fun _ => spaceQuaternionPartial_eq_fderiv j (hF _)

/-- **`∂² = −Δ`** [BDeSSqh, §3]: for `F` of class `C²`,
`∂(∂F) = −(∂_x² + ∂_y² + ∂_z²) F`. -/
theorem spaceQuaternionDirac_spaceQuaternionDirac {F : EuclideanPoint 3 → Quaternion ℝ} (hF : ContDiff ℝ 2 F)
    (x : EuclideanPoint 3) :
    spaceQuaternionDirac (spaceQuaternionDirac F) x = -∑ j, spaceQuaternionPartial j (spaceQuaternionPartial j F) x := by
  have hF1 : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ F) := hd.differentiable (by norm_num)
  set S := fderiv ℝ (fderiv ℝ F) x
  have hsymm : ∀ v w, S v w = S w v := fun v w =>
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)) v w
  have hP : ∀ i : Fin 3, HasFDerivAt (fun y => fderiv ℝ F y (Pi.single i 1 : EuclideanPoint 3))
      (S.flip (Pi.single i 1 : EuclideanPoint 3)) x := fun i => by
    simpa using (hdd x).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1 : EuclideanPoint 3) x)
  have hpp : ∀ i j, spaceQuaternionPartial j (spaceQuaternionPartial i F) x =
      S (Pi.single j 1) (Pi.single i 1) := fun i j => by
    rw [spaceQuaternionPartial_eq_fderiv_fun i hF1, spaceQuaternionPartial_eq_fderiv j (hP i).differentiableAt,
      (hP i).fderiv]
    simp
  have hD : spaceQuaternionDirac F = fun y => ∑ i, pureQuaternionUnit i * fderiv ℝ F y (Pi.single i 1) := by
    funext y; simp only [spaceQuaternionDirac, spaceQuaternionPartial_eq_fderiv _ (hF1 y)]
  have hDd : HasFDerivAt (spaceQuaternionDirac F)
      (∑ i : Fin 3, (ContinuousLinearMap.mul ℝ (Quaternion ℝ) (pureQuaternionUnit i)).comp
        (S.flip (Pi.single i 1 : EuclideanPoint 3))) x := by
    rw [hD]
    exact HasFDerivAt.fun_sum fun i _ =>
      (ContinuousLinearMap.mul ℝ (Quaternion ℝ) (pureQuaternionUnit i)).hasFDerivAt.comp x (hP i)
  have hDj : ∀ j, spaceQuaternionPartial j (spaceQuaternionDirac F) x =
      ∑ i, pureQuaternionUnit i * S (Pi.single j 1) (Pi.single i 1) := fun j => by
    rw [spaceQuaternionPartial_eq_fderiv j hDd.differentiableAt, hDd.fderiv]
    simp
  simp only [spaceQuaternionDirac, hDj, hpp]
  simp only [Fin.sum_univ_three, hsymm (Pi.single 1 1) (Pi.single 0 1),
    hsymm (Pi.single 2 1) (Pi.single 0 1), hsymm (Pi.single 2 1) (Pi.single 1 1)]
  ext <;> simp [pureQuaternionUnit, pureQuaternion] <;> ring

/-- `∂F = −div F⃗ + curl F⃗` for `F = f e₁ + g e₂ + h e₁₂`, `F⃗ = (f, g, h)`, at a point where `f, g, h`
are differentiable. -/
theorem spaceQuaternionDirac_vectorField {f g h : EuclideanPoint 3 → ℝ} {x : EuclideanPoint 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    spaceQuaternionDirac (fun y => f y • pureQuaternionUnit 0 + g y • pureQuaternionUnit 1 + h y • pureQuaternionUnit 2) x =
      ⟨-(smoothScalarPartial 0 f x + smoothScalarPartial 1 g x + smoothScalarPartial 2 h x),
        smoothScalarPartial 1 h x - smoothScalarPartial 2 g x,
        smoothScalarPartial 2 f x - smoothScalarPartial 0 h x,
        smoothScalarPartial 0 g x - smoothScalarPartial 1 f x⟩ := by
  have hd : HasFDerivAt
      (fun y => f y • pureQuaternionUnit 0 + g y • pureQuaternionUnit 1 + h y • pureQuaternionUnit 2)
      ((fderiv ℝ f x).smulRight (pureQuaternionUnit 0) + (fderiv ℝ g x).smulRight (pureQuaternionUnit 1) +
        (fderiv ℝ h x).smulRight (pureQuaternionUnit 2)) x := ((hf.hasFDerivAt.smul_const (pureQuaternionUnit 0)).add
    (hg.hasFDerivAt.smul_const (pureQuaternionUnit 1))).add (hh.hasFDerivAt.smul_const (pureQuaternionUnit 2))
  simp only [spaceQuaternionDirac, spaceQuaternionPartial_eq_fderiv _ hd.differentiableAt, hd.fderiv]
  simp only [Fin.sum_univ_three, smoothScalarPartial_eq_fderiv hf, smoothScalarPartial_eq_fderiv hg,
    smoothScalarPartial_eq_fderiv hh]
  ext <;> simp [pureQuaternionUnit, pureQuaternion] <;> ring

/-- **The Riesz system** [BDeSSqh, §3]: at a point where `f, g, h` are differentiable,
`F = f e₁ + g e₂ + h e₁₂` satisfies `∂F = 0` iff `div F⃗ = 0` and `curl F⃗ = 0`. -/
theorem spaceQuaternionDirac_eq_zero_iff_riesz {f g h : EuclideanPoint 3 → ℝ} {x : EuclideanPoint 3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    spaceQuaternionDirac (fun y => f y • pureQuaternionUnit 0 + g y • pureQuaternionUnit 1 + h y • pureQuaternionUnit 2) x = 0 ↔
      smoothScalarPartial 0 f x + smoothScalarPartial 1 g x + smoothScalarPartial 2 h x = 0 ∧
        (smoothScalarPartial 1 h x - smoothScalarPartial 2 g x = 0 ∧
          smoothScalarPartial 2 f x - smoothScalarPartial 0 h x = 0 ∧
          smoothScalarPartial 0 g x - smoothScalarPartial 1 f x = 0) := by
  rw [spaceQuaternionDirac_vectorField hf hg hh, Quaternion.ext_iff]
  simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_zero,
    QuaternionAlgebra.imK_zero, neg_eq_zero]

/-- **The Riesz system on an open set** [BDeSSqh, §3]: for `f, g, h` differentiable on `Ω`, `F` is left
monogenic in `Ω` iff `div F⃗ = 0` and `curl F⃗ = 0` in `Ω`. -/
theorem spaceQuaternionDirac_eqOn_zero_iff_riesz {f g h : EuclideanPoint 3 → ℝ} {Ω : Set (EuclideanPoint 3)}
    (hΩ : IsOpen Ω) (hf : DifferentiableOn ℝ f Ω) (hg : DifferentiableOn ℝ g Ω)
    (hh : DifferentiableOn ℝ h Ω) :
    (∀ x ∈ Ω, spaceQuaternionDirac
        (fun y => f y • pureQuaternionUnit 0 + g y • pureQuaternionUnit 1 + h y • pureQuaternionUnit 2) x = 0) ↔
      ∀ x ∈ Ω, smoothScalarPartial 0 f x + smoothScalarPartial 1 g x + smoothScalarPartial 2 h x = 0 ∧
        (smoothScalarPartial 1 h x - smoothScalarPartial 2 g x = 0 ∧
          smoothScalarPartial 2 f x - smoothScalarPartial 0 h x = 0 ∧
          smoothScalarPartial 0 g x - smoothScalarPartial 1 f x = 0) :=
  forall₂_congr fun x hx => spaceQuaternionDirac_eq_zero_iff_riesz ((hf x hx).differentiableAt (hΩ.mem_nhds hx))
    ((hg x hx).differentiableAt (hΩ.mem_nhds hx)) ((hh x hx).differentiableAt (hΩ.mem_nhds hx))

/-! ## The `ℍ`-Hermite polynomials -/

/-- `H_n(x) = (H_n)(x)` for the realized Clifford–Hermite polynomial `H_n(1)`. -/
theorem quaternionHermite_eq_realize (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite n x = quaternionCornerHom
      (cliffordPolynomialRealize 3 (cliffordHermite n (CliffordPolynomial.ofClifford 1)) x) := by
  rw [← cliffordHermiteRadial_zero, quaternionCornerHom_cliffordHermiteRadial]

/-- **The recurrence relation** [BDeSSqh, §4.1]: `H_{n+1}(x) = (x − ∂) H_n(x)`. -/
theorem quaternionHermite_succ (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite (n + 1) x =
      pureQuaternion x * quaternionHermite n x - spaceQuaternionDirac (quaternionHermite n) x := by
  have hs := cliffordPolynomialRealize_smooth (cliffordHermite n (CliffordPolynomial.ofClifford
    (1 : EuclideanCliffordAlgebra 3)))
  have hfun : quaternionHermite n = fun y => quaternionCornerHom
      (cliffordPolynomialRealize 3 (cliffordHermite n (CliffordPolynomial.ofClifford 1)) y) :=
    funext (quaternionHermite_eq_realize n)
  rw [quaternionHermite_eq_realize, cliffordHermite_succ, map_sub, cliffordPolynomialRealize_polynomialPosition,
    ← smoothDirac_cliffordPolynomialRealize, Pi.sub_apply, map_sub, smoothPosition, map_mul,
    quaternionCornerHom_ι_eq_pureQuaternion, quaternionCornerHom_smoothDirac (hs.differentiable_cliffordCoordinates x),
    ← hfun, ← quaternionHermite_eq_realize]

/-- The radial Hermite polynomial of `ℝ³` in closed form for `n ≤ 4`. -/
theorem hermiteRadial_three_le_four :
    hermiteRadial 3 0 = 1 ∧ hermiteRadial 3 1 = Polynomial.X ∧
      hermiteRadial 3 2 = Polynomial.X ^ 2 + 3 ∧
      hermiteRadial 3 3 = Polynomial.X ^ 3 + 5 * Polynomial.X ∧
      hermiteRadial 3 4 = Polynomial.X ^ 4 + 10 * Polynomial.X ^ 2 + 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hermiteRadial, hermiteCoeff, hermiteFactor, Finset.sum_range_succ,
      Finset.prod_Ico_eq_prod_range] <;> simp only [map_ofNat] <;> ring

/-- **The first `ℍ`-Hermite polynomials** [BDeSSqh, §4.1], with `r = |x|`:
`H₀ = 1`, `H₁ = x`, `H₂ = x² + 3 = −r² + 3`, `H₃ = x³ + 5x`, `H₄ = x⁴ + 10x² + 15 = r⁴ − 10r² + 15`. -/
theorem quaternionHermite_le_four (x : EuclideanPoint 3) :
    quaternionHermite 0 x = 1 ∧ quaternionHermite 1 x = pureQuaternion x ∧
      quaternionHermite 2 x = pureQuaternion x ^ 2 + 3 ∧
      quaternionHermite 2 x = ((-euclideanNormSq x + 3 : ℝ) : Quaternion ℝ) ∧
      quaternionHermite 3 x = pureQuaternion x ^ 3 + 5 * pureQuaternion x ∧
      quaternionHermite 4 x = pureQuaternion x ^ 4 + 10 * pureQuaternion x ^ 2 + 15 ∧
      quaternionHermite 4 x = ((euclideanNormSq x ^ 2 - 10 * euclideanNormSq x + 15 : ℝ) : Quaternion ℝ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hermiteRadial_three_le_four
  have hsq := (pureQuaternion_sq x).2.2
  have h4' : pureQuaternion x ^ 4 = ((euclideanNormSq x ^ 2 : ℝ) : Quaternion ℝ) := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hsq, neg_sq, ← Quaternion.coe_pow]
  simp only [quaternionHermite, h0, h1, h2, h3, h4, map_add, map_pow, map_mul, map_one,
    Polynomial.aeval_X, map_ofNat (Polynomial.aeval (pureQuaternion x))]
  refine ⟨trivial, trivial, trivial, ?_, trivial, trivial, ?_⟩
  · rw [hsq]; push_cast; abel
  · rw [hsq, h4']
    ext <;> simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat, QuaternionAlgebra.imJ_ofNat,
      QuaternionAlgebra.imK_ofNat, sq]; ring

/-- `H₃(x) = (−r³ + 5r) ω`, `x = r ω`, `r = |x|`. -/
theorem quaternionHermite_three_eq_polar {x : EuclideanPoint 3} (hx : x ≠ 0) :
    quaternionHermite 3 x =
      (-√(euclideanNormSq x) ^ 3 + 5 * √(euclideanNormSq x)) •
        ((√(euclideanNormSq x))⁻¹ • pureQuaternion x) := by
  have hr : 0 < √(euclideanNormSq x) := Real.sqrt_pos.2 (euclideanNormSq_pos hx)
  have hr2 : √(euclideanNormSq x) ^ 2 = euclideanNormSq x := Real.sq_sqrt (euclideanNormSq_nonneg x)
  rw [(quaternionHermite_le_four x).2.2.2.2.1, smul_smul, pow_succ, (pureQuaternion_sq x).2.2]
  set r := √(euclideanNormSq x)
  rw [show (-r ^ 3 + 5 * r) * r⁻¹ = -euclideanNormSq x + 5 by rw [← hr2]; field_simp]
  ext <;> simp [pureQuaternion, QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;> ring

/-- **Spherical co-ordinates** [BDeSSqh, §4.1]: every `ω ∈ S²` is
`sin θ cos φ e₁ + sin θ sin φ e₂ + cos θ e₁₂` with `θ ∈ [0, π]`, `φ ∈ [0, 2π]`, and every
`x ≠ 0` is `x = r ω`, `r = |x|`, `ω ∈ S²`. -/
theorem exists_sphericalCoordinates (x : EuclideanPoint 3) :
    ∃ r θ φ : ℝ, r = √(euclideanNormSq x) ∧ θ ∈ Set.Icc 0 π ∧ φ ∈ Set.Icc 0 (2 * π) ∧
      pureQuaternion x = r • (Real.sin θ * Real.cos φ) • pureQuaternionUnit 0 +
        r • (Real.sin θ * Real.sin φ) • pureQuaternionUnit 1 + r • Real.cos θ • pureQuaternionUnit 2 := by
  set r := √(euclideanNormSq x) with hr
  have hn : euclideanNormSq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [euclideanNormSq, Fin.sum_univ_three]
  set z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  set φ' := Complex.arg z
  set φ := if φ' < 0 then φ' + 2 * π else φ'
  have hcφ : Real.cos φ = Real.cos φ' := by
    simp only [φ]; split_ifs <;> simp [Real.cos_add_two_pi]
  have hsφ : Real.sin φ = Real.sin φ' := by
    simp only [φ]; split_ifs <;> simp [Real.sin_add_two_pi]
  have hφ : φ ∈ Set.Icc 0 (2 * π) := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    simp only [φ]; split_ifs with h
    · constructor <;> linarith
    · constructor <;> linarith [Real.pi_pos]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (euclideanNormSq x)) with h0 | hpos
  · have hx : euclideanNormSq x = 0 := by
      have := Real.sqrt_eq_zero'.1 h0.symm; linarith [euclideanNormSq_nonneg x]
    have h0' : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    refine ⟨r, 0, 0, rfl, ⟨le_rfl, Real.pi_pos.le⟩, ⟨le_rfl, by positivity⟩, ?_⟩
    have hr0 : r = 0 := h0.symm
    ext <;> simp [pureQuaternion, hr0, h0'.1, h0'.2.1, h0'.2.2]
  · have hrp : 0 < r := hpos
    have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [hr, Real.sq_sqrt (euclideanNormSq_nonneg x), hn]
    set t := x 2 / r
    have hrt : r * t = x 2 := mul_div_cancel₀ _ hrp.ne'
    have ht1 : t ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), hr2]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have ht : -1 ≤ t ∧ t ≤ 1 := by constructor <;> nlinarith [sq_nonneg (t + 1), sq_nonneg (t - 1)]
    have hs : r * Real.sin (Real.arccos t) = ‖z‖ := by
      rw [Real.sin_arccos, hz, ← Real.sqrt_sq hrp.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      rw [mul_sub, mul_one, ← mul_pow, hrt, hr2]; ring
    refine ⟨r, Real.arccos t, φ, rfl, ⟨Real.arccos_nonneg t, Real.arccos_le_pi t⟩, hφ, ?_⟩
    have e0 : r * (Real.sin (Real.arccos t) * Real.cos φ) = x 0 := by
      rw [← mul_assoc, hs, hcφ, Complex.norm_mul_cos_arg]
    have e1 : r * (Real.sin (Real.arccos t) * Real.sin φ) = x 1 := by
      rw [← mul_assoc, hs, hsφ, Complex.norm_mul_sin_arg]
    have e2 : r * Real.cos (Real.arccos t) = x 2 := by rw [Real.cos_arccos ht.1 ht.2, hrt]
    rw [smul_smul, smul_smul, smul_smul, e0, e1, e2, pureQuaternion_eq_sum]

/-- `H_n(x) = h(|x|²) x^{n mod 2}`, `h` the profile of the radial Hermite polynomial of `ℝ³`. -/
theorem quaternionHermite_eq_profile_smul (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite n x = hermiteRadialProfile 3 n (euclideanNormSq x) • pureQuaternion x ^ (n % 2) := by
  rw [← quaternionCornerHom_cliffordHermiteRadial, cliffordHermiteRadial_eq_profile_smul, map_smul,
    map_pow, quaternionCornerHom_ι_eq_pureQuaternion]

/-- **[BDeSSqh, §4.1]**: `H_{2k}(x)` is real valued. -/
theorem quaternionHermite_eq_coe_of_even {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    quaternionHermite n x = ((hermiteRadialProfile 3 n (euclideanNormSq x) : ℝ) : Quaternion ℝ) := by
  rw [quaternionHermite_eq_profile_smul, Nat.even_iff.1 hn, pow_zero, ← Quaternion.coe_mul_eq_smul, mul_one]

/-- **[BDeSSqh, §4.1]**: `H_{2k+1}(x)` is `ℍ^{(p)}`-valued, `H_{2k+1}(x) = h(|x|²) x`. -/
theorem quaternionHermite_eq_smul_of_odd {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    quaternionHermite n x = hermiteRadialProfile 3 n (euclideanNormSq x) • pureQuaternion x ∧
      (quaternionHermite n x).re = 0 := by
  rw [quaternionHermite_eq_profile_smul, Nat.odd_iff.1 hn, pow_one]
  exact ⟨rfl, by simp [pureQuaternion]⟩

/-- **[BDeSSqh, §4.1]**: `H_n` is a polynomial of degree `n` in `x`. -/
theorem natDegree_hermiteRadial_three (n : ℕ) : (hermiteRadial 3 n).natDegree = n := by
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    have := Finset.mem_range.1 hi
    have := Nat.div_add_mod n 2
    omega
  · rw [coeff_hermiteRadial_self]; exact one_ne_zero

/-- **[BDeSSqh, §4.1]**: `H_{2k}` only contains even powers of `x`, `H_{2k+1}` only odd ones. -/
theorem coeff_hermiteRadial_three_eq_zero {n j : ℕ} (hj : j % 2 ≠ n % 2) :
    (hermiteRadial 3 n).coeff j = 0 := by
  simp only [hermiteRadial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right_iff.2 (fun h => by omega), mul_zero]

/-- The integrand of the scaled orthogonality relation of `ℝ³` is integrable in coordinates. -/
theorem integrable_coords_window_sq_smul_cliffordConj_mul {σ : ℝ} (hσ : σ ≠ 0) (n n' : ℕ) :
    Integrable fun x : EuclideanPoint 3 => euclideanCliffordCoordinateEquiv 3
      (cliffordHermiteWindow σ x ^ 2 • (cliffordConj (cliffordHermiteRadial 3 0 n ((√2 / σ) • x)) *
        cliffordHermiteRadial 3 0 n' ((√2 / σ) • x))) := by
  have hc : (√2 / σ) ≠ 0 := div_ne_zero (by positivity) hσ
  refine ((integrable_gaussianTerm 1 (cliffordHermite n (CliffordPolynomial.ofClifford 1)) 1
    (cliffordHermite n' (CliffordPolynomial.ofClifford 1))).comp_smul hc).congr
      (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussianTerm, map_one, one_smul, mul_one]
  rw [← cliffordHermiteRadial_zero, ← cliffordHermiteRadial_zero, cliffordHermiteWindow_sq_eq_gaussian hσ]

/-- The integrand of the scaled orthogonality relation is integrable. -/
theorem integrable_window_sq_smul_star_quaternionHermite_mul {σ : ℝ} (hσ : σ ≠ 0) (n n' : ℕ) :
    Integrable fun x : EuclideanPoint 3 => cliffordHermiteWindow σ x ^ 2 •
      (star (quaternionHermite n ((√2 / σ) • x)) * quaternionHermite n' ((√2 / σ) • x)) := by
  refine (Integrable.quaternionCornerHom
    (integrable_coords_window_sq_smul_cliffordConj_mul hσ n n')).congr
      (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul, map_mul, quaternionCornerHom_cliffordConj,
    quaternionCornerHom_cliffordHermiteRadial]

/-- **The orthogonality relation**, scaled [BDeSSqh, §4.2]:
`∫ H̄_n(√2x/σ) H_{n'}(√2x/σ) V^σ(x)² dV(x) = σ³/2^{3/2} γ_n δ_{n,n'}`. -/
theorem integral_window_sq_smul_star_quaternionHermite_mul {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    ∫ x : EuclideanPoint 3, cliffordHermiteWindow σ x ^ 2 •
        (star (quaternionHermite n ((√2 / σ) • x)) * quaternionHermite n' ((√2 / σ) • x)) =
      if n = n' then
        ((σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0 : ℝ) : Quaternion ℝ)
      else 0 := by
  have h := congrArg quaternionCornerHom
    (cliffordIntegral_cliffordConj_cliffordHermiteRadial_mul (m := 3) (by norm_num) hσ n n')
  rw [quaternionCornerHom_cliffordIntegral
    (integrable_coords_window_sq_smul_cliffordConj_mul hσ.ne' n n')] at h
  simp only [map_smul, map_mul, quaternionCornerHom_cliffordConj,
    quaternionCornerHom_cliffordHermiteRadial] at h
  rw [h]
  split_ifs
  · rw [map_smul, map_one, ← Quaternion.coe_mul_eq_smul, mul_one]; norm_num
  · exact map_zero _

/-- **The orthogonality relation (4)** [BDeSSqh, §4.1]:
`∫ exp(−|x|²/2) H̄_k(x) H_l(x) dV(x) = γ_k δ_{k,l}`. -/
theorem integral_exp_smul_star_quaternionHermite_mul (k l : ℕ) :
    ∫ x : EuclideanPoint 3, Real.exp (-euclideanNormSq x / 2) •
        (star (quaternionHermite k x) * quaternionHermite l x) =
      if k = l then ((cliffordHermiteTransformConst 3 k 0 : ℝ) : Quaternion ℝ) else 0 := by
  have h := integral_window_sq_smul_star_quaternionHermite_mul (σ := √2) (by positivity) k l
  have h1 : √2 / √2 = 1 := div_self (by positivity)
  have h2 : (√2 : ℝ) ^ 3 / 2 ^ ((3 : ℝ) / 2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  simp only [h1, one_smul, cliffordHermiteWindow_sq, Real.sq_sqrt zero_le_two, h2, one_mul] at h
  exact h

/-- **[BDeSSqh, §4.1]**: `γ_{2p} = 2^{2p+3/2} p! π^{3/2} Γ(3/2 + p)/Γ(3/2)`. -/
theorem cliffordHermiteTransformConst_three_two_mul (p : ℕ) :
    cliffordHermiteTransformConst 3 (2 * p) 0 =
      2 ^ (2 * (p : ℝ) + 3 / 2) * p.factorial * π ^ ((3 : ℝ) / 2) *
        Real.Gamma (3 / 2 + p) / Real.Gamma (3 / 2) := by
  rw [cliffordHermiteTransformConst_two_mul_zero]; norm_num

/-- **[BDeSSqh, §4.1]**: `γ_{2p+1} = 2^{2p+3/2+1} p! π^{3/2} Γ(3/2 + p + 1)/Γ(3/2)`. -/
theorem cliffordHermiteTransformConst_three_two_mul_add_one (p : ℕ) :
    cliffordHermiteTransformConst 3 (2 * p + 1) 0 =
      2 ^ (2 * (p : ℝ) + 3 / 2 + 1) * p.factorial * π ^ ((3 : ℝ) / 2) *
        Real.Gamma (3 / 2 + p + 1) / Real.Gamma (3 / 2) := by
  rw [cliffordHermiteTransformConst_two_mul_add_one_zero]; norm_num

/-! ## The `ℍ`-Hermite transform -/

/-- **The decomposition (5)** [BDeSSqh, §4.2]: `L(x) = W^σ(x)⁻¹ ∑_{p ∈ P} L(x) V^σ(x − p)` for an
`ℍ`-valued signal, wherever the weight is nonzero. -/
theorem eq_cliffordHermiteWeight_inv_smul_tsum {σ : ℝ} {P : Set (EuclideanPoint 3)}
    (L : EuclideanPoint 3 → Quaternion ℝ) {x : EuclideanPoint 3} (hW : cliffordHermiteWeight σ P x ≠ 0) :
    L x = (cliffordHermiteWeight σ P x)⁻¹ •
      ∑' p : P, cliffordHermiteWindow σ (x - (p : EuclideanPoint 3)) • L x := by
  have hs : Summable fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint 3)) := by
    by_contra h
    exact hW (tsum_eq_zero_of_not_summable h)
  rw [hs.tsum_smul_const, ← cliffordHermiteWeight, smul_smul, inv_mul_cancel₀ hW, one_smul]

/-- `K̄_n^σ K_{n'}^σ = V^σ² H̄_n(√2·/σ) H_{n'}(√2·/σ)`. -/
theorem star_quaternionHermiteFunction_mul (σ : ℝ) (n n' : ℕ) (x : EuclideanPoint 3) :
    star (quaternionHermiteFunction σ n x) * quaternionHermiteFunction σ n' x =
      cliffordHermiteWindow σ x ^ 2 •
        (star (quaternionHermite n ((√2 / σ) • x)) * quaternionHermite n' ((√2 / σ) • x)) := by
  rw [quaternionHermiteFunction, quaternionHermiteFunction, Quaternion.star_smul, smul_mul_smul_comm, sq]

/-- **[BDeSSqh, §4.2]**: `∫ K̄_n^σ(x) K_{n'}^σ(x) dV(x) = σ³/2^{3/2} γ_n δ_{n,n'}`. -/
theorem integral_star_quaternionHermiteFunction_mul {σ : ℝ} (hσ : 0 < σ) (n n' : ℕ) :
    ∫ x : EuclideanPoint 3, star (quaternionHermiteFunction σ n x) * quaternionHermiteFunction σ n' x =
      if n = n' then
        ((σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0 : ℝ) : Quaternion ℝ)
      else 0 := by
  simp only [star_quaternionHermiteFunction_mul]
  exact integral_window_sq_smul_star_quaternionHermite_mul hσ n n'

/-- `K̄_j^σ K_n^σ` is integrable. -/
theorem integrable_star_quaternionHermiteFunction_mul {σ : ℝ} (hσ : σ ≠ 0) (n n' : ℕ) :
    Integrable fun x : EuclideanPoint 3 =>
      star (quaternionHermiteFunction σ n x) * quaternionHermiteFunction σ n' x := by
  simp only [star_quaternionHermiteFunction_mul]
  exact integrable_window_sq_smul_star_quaternionHermite_mul hσ n n'

/-- **[BDeSSqh, §4.2]**: the `K_n^σ` are scalar valued for even `n`. -/
theorem quaternionHermiteFunction_eq_coe_of_even (σ : ℝ) {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    ∃ r : ℝ, quaternionHermiteFunction σ n x = r := by
  refine ⟨cliffordHermiteWindow σ x * hermiteRadialProfile 3 n (euclideanNormSq ((√2 / σ) • x)), ?_⟩
  rw [quaternionHermiteFunction, quaternionHermite_eq_coe_of_even hn, ← Quaternion.coe_mul_eq_smul,
    Quaternion.coe_mul]

/-- **[BDeSSqh, §4.2]**: the `K_n^σ` are `ℍ^{(p)}`-valued for odd `n`. -/
theorem re_quaternionHermiteFunction_of_odd (σ : ℝ) {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    (quaternionHermiteFunction σ n x).re = 0 := by
  rw [quaternionHermiteFunction, Quaternion.re_smul, (quaternionHermite_eq_smul_of_odd hn _).2, smul_zero]

/-- **[BDeSSqh, §4.2]**, the second form of the coefficients:
`L_n^σ(p) = 2^{3/2}/(σ³ γ_n) ∫ L(x) K_n^σ(x − p) V^σ(x − p) dV(x)`. -/
theorem quaternionHermiteCoeff_eq_function (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p =
      (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ x, cliffordHermiteWindow σ (x - p) • (L x * quaternionHermiteFunction σ n (x - p)) := by
  rw [quaternionHermiteCoeff]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [quaternionHermiteFunction, mul_smul_comm, smul_smul, sq]

/-- `V^σ(x − p)² L(x) H_n(√2(x − p)/σ) = (V^σ(x − p) L(x)) K_n^σ(x − p)`. -/
theorem window_sq_smul_mul_eq (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p x : EuclideanPoint 3) :
    cliffordHermiteWindow σ (x - p) ^ 2 • (L x * quaternionHermite n ((√2 / σ) • (x - p))) =
      (cliffordHermiteWindow σ (x - p) • L x) * quaternionHermiteFunction σ n (x - p) := by
  rw [quaternionHermiteFunction, smul_mul_smul_comm, sq]

/-- **[BDeSSqh, §4.2]**, corrected (6), the coefficients ("Here we have put"): the coefficients of a
finite expansion `V^σ(x − p) L(x) = ∑_{j ∈ I} a_j K̄_j^σ(x − p)` of the localized `ℍ`-valued
signal are the `ℍ`-Hermite coefficients `L_j^σ(p)`. -/
theorem eq_quaternionHermiteCoeff_of_eq_sum {σ : ℝ} (hσ : 0 < σ) {L : EuclideanPoint 3 → Quaternion ℝ}
    {p : EuclideanPoint 3} (I : Finset ℕ) (a : ℕ → Quaternion ℝ)
    (h : ∀ x, cliffordHermiteWindow σ (x - p) • L x =
      ∑ j ∈ I, a j * star (quaternionHermiteFunction σ j (x - p)))
    {n : ℕ} (hn : n ∈ I) :
    a n = quaternionHermiteCoeff σ L n p := by
  have hγ := (cliffordHermiteTransformConst_pos (m := 3) (by norm_num) n 0).ne'
  have hint : ∀ j ∈ I, Integrable fun x : EuclideanPoint 3 =>
      a j * (star (quaternionHermiteFunction σ j (x - p)) * quaternionHermiteFunction σ n (x - p)) :=
    fun j _ => ((integrable_star_quaternionHermiteFunction_mul hσ.ne' j n).comp_sub_right p).const_mul _
  have hI : ∫ x, cliffordHermiteWindow σ (x - p) ^ 2 • (L x * quaternionHermite n ((√2 / σ) • (x - p))) =
      ((σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0 : ℝ) : Quaternion ℝ) * a n := by
    simp only [window_sq_smul_mul_eq, h, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum I hint]
    rw [Finset.sum_congr rfl fun j _ => integral_quaternion_mul_left (a j)
      ((integrable_star_quaternionHermiteFunction_mul hσ.ne' j n).comp_sub_right p)]
    rw [Finset.sum_congr rfl fun j _ => by
      rw [integral_sub_right_eq_self (fun x => star (quaternionHermiteFunction σ j x) *
        quaternionHermiteFunction σ n x) p, integral_star_quaternionHermiteFunction_mul hσ]]
    rw [Finset.sum_eq_single n (fun j _ hj => by simp [hj]) (fun h' => absurd hn h')]
    simp only [↓reduceIte]
    rw [← Quaternion.coe_commute]
  rw [quaternionHermiteCoeff, hI, ← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← Quaternion.coe_mul]
  have : 2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0) *
      (σ ^ 3 / 2 ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0) = 1 := by
    field_simp
  rw [this, Quaternion.coe_one, one_mul]

/-- **[BDeSSqh, §4.2]**: `L_n^σ(p) = ∫ L(x) D_n^σ(p − x) dV(x)`, the convolution with the filter. -/
theorem quaternionHermiteCoeff_eq_integral_filter (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p = ∫ x, L x * quaternionHermiteFilter σ n (p - x) := by
  rw [quaternionHermiteCoeff, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [quaternionHermiteFilter, neg_sub, mul_smul_comm, smul_smul, ← smul_neg]

/-- **[BDeSSqh, §4.2]**, the second form of the filter functions:
`D_n^σ(x) = (−1)ⁿ 2^{3/2}/(σ³ γ_n) H_n(√2x/σ) exp(−|x|²/σ²)`. -/
theorem quaternionHermiteFilter_eq (σ : ℝ) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ n x =
      ((-1) ^ n * 2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0) *
        Real.exp (-euclideanNormSq x / σ ^ 2)) • quaternionHermite n ((√2 / σ) • x) := by
  rw [quaternionHermiteFilter, quaternionHermite_neg, cliffordHermiteWindow_neg, cliffordHermiteWindow_sq,
    smul_smul]
  congr 1
  ring

/-- `φ(D_n^σ) = D_n^σ`: the `ℍ`-Hermite filters are the images of the Clifford–Hermite filters. -/
theorem quaternionCornerHom_cliffordHermiteFilter (σ : ℝ) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionCornerHom (cliffordHermiteFilter σ n x) = quaternionHermiteFilter σ n x := by
  rw [cliffordHermiteFilter, quaternionHermiteFilter, map_smul, map_smul,
    quaternionCornerHom_cliffordHermiteRadial, smul_smul, neg_smul]
  norm_num

/-- **[BDeSSqh, §4.2]**, the third form of the filter functions:
`D_n^σ(x) = 2^{(3−n)/2} σ^{n−3}/γ_n ∂ⁿ exp(−|x|²/σ²)`. -/
theorem quaternionHermiteFilter_eq_iterate_spaceQuaternionDirac {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ n x =
      (2 ^ ((3 - (n : ℝ)) / 2) * σ ^ ((n : ℝ) - 3) / cliffordHermiteTransformConst 3 n 0) •
        spaceQuaternionDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • (1 : Quaternion ℝ)) x := by
  rw [← quaternionCornerHom_cliffordHermiteFilter, cliffordHermiteFilter_eq_iterate_smoothDirac hσ,
    map_smul, quaternionCornerHom_iterate_smoothDirac (cliffordSmooth_gaussian_smul_one _)]
  simp only [quaternionCornerHom_smul_one]
  norm_num

/-- `D_n^σ(x) = (−1)ⁿ 2^{3/2}/(σ³γ_n) ψ_n(√2x/σ)`: the filter is a dilate of the wavelet. -/
theorem quaternionHermiteFilter_eq_wavelet {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    quaternionHermiteFilter σ n = fun x =>
      ((-1) ^ n * 2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        quaternionHermiteWavelet n ((σ / √2)⁻¹ • (x - 0)) := by
  funext x
  rw [quaternionHermiteFilter_eq, quaternionHermiteWavelet, smul_smul, sub_zero, inv_div,
    euclideanNormSq_smul]
  congr 3
  rw [div_pow, Real.sq_sqrt zero_le_two]
  field_simp

/-- **[BDeSSqh, §4.2]**, the Fourier transform of the filter functions, in spherical co-ordinates
`u = ρ ξ`, `ξ ∈ S²`: `D̂_n^σ(u) = (iσ)ⁿ/(γ_n 2^{n/2}) (2π)^{3/2} ξⁿ ρⁿ exp(−σ²ρ²/4)`. -/
theorem quaternionFourier_quaternionHermiteFilter {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (ρ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ‖ξ‖ = 1) :
    quaternionFourier (quaternionHermiteFilter σ n) (ρ • ξ) =
      ((Complex.I * σ) ^ n / (cliffordHermiteTransformConst 3 n 0 * 2 ^ ((n : ℝ) / 2) : ℝ) *
          ((2 * π) ^ ((3 : ℝ) / 2) : ℝ) * ((ρ ^ n * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) : ℝ) : ℂ)) •
        quaternionToComplex (pureQuaternion (WithLp.ofLp ξ) ^ n) := by
  have ha : 0 < σ / √2 := by positivity
  have hγ := (cliffordHermiteTransformConst_pos (m := 3) (by norm_num) n 0).ne'
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hξ2 : euclideanNormSq (WithLp.ofLp ξ) = 1 := by
    rw [← norm_sq_eq_euclideanNormSq_ofLp, hξ, one_pow]
  rw [quaternionHermiteFilter_eq_wavelet hσ, quaternionFourier_smul_dilate_translate _ _ ha,
    quaternionFourier_quaternionHermiteWavelet, smul_smul, WithLp.ofLp_smul, WithLp.ofLp_smul,
    pureQuaternion_smul, pureQuaternion_smul, smul_pow, smul_pow, map_smul, map_smul,
    euclideanNormSq_smul, euclideanNormSq_smul, hξ2, mul_one, smul_smul, ← Complex.coe_smul, smul_smul]
  simp only [WithLp.toLp_zero, inner_zero_left, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, mul_one]
  congr 1
  have h2n : (2 : ℝ) ^ ((n : ℝ) / 2) = √2 ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; ring_nf
  have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = √2 ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have he : Real.exp (-((σ / √2) ^ 2 * ρ ^ 2) / 2) = Real.exp (-(σ ^ 2 * ρ ^ 2) / 4) := by
    congr 1; rw [div_pow, hs2]; ring
  have hI : (-1 : ℂ) ^ n * (-Complex.I) ^ n = Complex.I ^ n := by
    rw [← mul_pow]; simp
  rw [h2n, h32, he]
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√2 : ℝ) ≠ 0)
  have hσ0 : ((σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hγ0 : ((cliffordHermiteTransformConst 3 n 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hγ
  push_cast
  field_simp
  rw [mul_pow, ← hI]
  have hk : ((√2 : ℝ) : ℂ) ^ n * (((√2 : ℝ) : ℂ))⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs0, one_pow]
  linear_combination (Complex.I ^ n * (σ : ℂ) ^ n * (ρ : ℂ) ^ n * (-1) ^ (n * 2)) * hk

/-! ## Scalar and pure quaternion coefficients -/

/-- **[BDeSSqh, §4.2]**: the coefficients of a real signal of even order are scalar. -/
theorem quaternionHermiteCoeff_ofReal_even (σ : ℝ) (L : EuclideanPoint 3 → ℝ) {n : ℕ} (hn : Even n)
    (p : EuclideanPoint 3) : ∃ r : ℝ, quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) n p = r := by
  refine ⟨(2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) *
    ∫ x, cliffordHermiteWindow σ (x - p) ^ 2 * (L x *
      hermiteRadialProfile 3 n (euclideanNormSq ((√2 / σ) • (x - p)))), ?_⟩
  rw [quaternionHermiteCoeff]
  simp only [quaternionHermite_eq_coe_of_even hn, ← Quaternion.coe_mul, ← Quaternion.coe_mul_eq_smul,
    integral_coe_quaternion]

/-- **[BDeSSqh, §4.2]**: the coefficients of a real signal of odd order are `ℍ^{(p)}`-valued. -/
theorem re_quaternionHermiteCoeff_ofReal_odd (σ : ℝ) (L : EuclideanPoint 3 → ℝ) {n : ℕ} (hn : Odd n)
    (p : EuclideanPoint 3) : (quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) n p).re = 0 := by
  rw [quaternionHermiteCoeff, Quaternion.re_smul, re_integral_quaternion_eq_zero, smul_zero]
  intro x
  rw [Quaternion.re_smul, Quaternion.coe_mul_eq_smul, Quaternion.re_smul,
    (quaternionHermite_eq_smul_of_odd hn _).2, smul_zero, smul_zero]

/-- **[BDeSSqh, §4.3]**: the coefficients of even order of an `ℍ^{(p)}`-valued signal are
`ℍ^{(p)}`-valued. -/
theorem re_quaternionHermiteCoeff_pure_even (σ : ℝ) {L : EuclideanPoint 3 → Quaternion ℝ}
    (hL : ∀ x, (L x).re = 0) {n : ℕ} (hn : Even n) (p : EuclideanPoint 3) :
    (quaternionHermiteCoeff σ L n p).re = 0 := by
  rw [quaternionHermiteCoeff, Quaternion.re_smul, re_integral_quaternion_eq_zero, smul_zero]
  intro x
  rw [Quaternion.re_smul, quaternionHermite_eq_coe_of_even hn, Quaternion.mul_coe_eq_smul, Quaternion.re_smul,
    hL, smul_zero, smul_zero]

/-- **[BDeSSqh, §4.2]**, the second form of the pattern functions:
`Q_j^σ(x) = H̄_j(√2x/σ) V^σ(x)/W^σ(x)`. -/
theorem quaternionHermitePattern_eq (σ : ℝ) (P : Set (EuclideanPoint 3)) (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermitePattern σ P n x =
      (cliffordHermiteWindow σ x / cliffordHermiteWeight σ P x) • star (quaternionHermite n ((√2 / σ) • x)) := by
  rw [quaternionHermitePattern, quaternionHermiteFunction, Quaternion.star_smul, smul_smul, inv_mul_eq_div]

/-! ## The printed (6) and (10) -/

/-- The coefficients centred at `p`. -/
theorem quaternionHermiteCoeff_eq_centred (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p =
      (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ y, cliffordHermiteWindow σ y ^ 2 • (L (p + y) * quaternionHermite n ((√2 / σ) • y)) := by
  rw [quaternionHermiteCoeff, ← integral_add_left_eq_self _ p]
  simp only [add_sub_cancel_left]

/-- An `ℍ`-valued function that a measure-preserving equivalence turns into its negative has
integral zero. -/
theorem integral_eq_zero_of_comp_eq_neg_quaternion (e : EuclideanPoint 3 ≃ᵐ EuclideanPoint 3)
    (he : MeasurePreserving e) {G : EuclideanPoint 3 → Quaternion ℝ} (hG : ∀ y, G (e y) = -G y) :
    ∫ y, G y = 0 := by
  have h1 := he.integral_comp' G
  simp only [hG, integral_neg] at h1
  have h2 : (2 : ℝ) • ∫ y, G y = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h1]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **All coefficients vanish** for a real signal even about `p` and odd under a reflection about
`p`. -/
theorem quaternionHermiteCoeff_eq_zero_of_symm {L : EuclideanPoint 3 → ℝ} {p : EuclideanPoint 3}
    (i : Fin 3) (hL : ∀ y, L (p + -y) = L (p + y)) (hR : ∀ y, L (p + coordReflection i y) = -L (p + y))
    (σ : ℝ) (n : ℕ) : quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) n p = 0 := by
  rw [quaternionHermiteCoeff_eq_centred]
  rcases Nat.even_or_odd n with hn | hn
  · rw [integral_eq_zero_of_comp_eq_neg_quaternion (coordReflection i) (measurePreserving_coordReflection i),
      smul_zero]
    intro y
    rw [hR, cliffordHermiteWindow, euclideanNormSq_coordReflection, ← cliffordHermiteWindow,
      ← coordReflection_smul, quaternionHermite_eq_coe_of_even hn, quaternionHermite_eq_coe_of_even hn,
      euclideanNormSq_coordReflection, Quaternion.coe_neg, neg_mul, smul_neg]
  · rw [integral_eq_zero_of_comp_eq_neg_quaternion (MeasurableEquiv.neg _) (Measure.measurePreserving_neg _),
      smul_zero]
    intro y
    change cliffordHermiteWindow σ (-y) ^ 2 • ((L (p + -y) : Quaternion ℝ) *
      quaternionHermite n ((√2 / σ) • -y)) = _
    rw [hL, cliffordHermiteWindow_neg, smul_neg, quaternionHermite_neg, hn.neg_one_pow, neg_one_smul,
      mul_neg, smul_neg]

/-- **The expansion (6) of the localized signal is false** as printed ([BDeSSqh, §4.2, (6)]), for every
`σ`, already for real Schwartz signals and with the series read as a `tsum`: at `p = 0` the signal
`x y e^{−|x|²/2}` has all its coefficients zero. -/
theorem not_forall_quaternionHermiteLocalizedExpansion_printed (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint 3 → Quaternion ℝ,
      (∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ,
        ∀ x, L x = (f ((euclideanSpaceEquiv 3).symm x) : Quaternion ℝ)) →
      ∀ p x : EuclideanPoint 3,
        cliffordHermiteWindow σ (x - p) • L x =
          ∑' j, quaternionHermiteCoeff σ L j p * star (quaternionHermiteFunction σ j (x - p)) := by
  intro h
  obtain ⟨f, hf⟩ := exists_schwartz_cliffordHermiteWitness (m := 3) 0 1
  have h0 := h (fun x => (cliffordHermiteWitness 0 1 x : Quaternion ℝ)) ⟨f, fun x => by rw [hf]⟩ 0 ![1, 1, 0]
  simp only [quaternionHermiteCoeff_eq_zero_of_symm (L := cliffordHermiteWitness 0 1) (p := 0) 0
    (fun y => by simp [cliffordHermiteWitness_neg])
    (fun y => by simp [cliffordHermiteWitness_coordReflection (show (0 : Fin 3) ≠ 1 by decide)]),
    zero_mul, tsum_zero, sub_zero] at h0
  have hx : cliffordHermiteWitness 0 1 (![1, 1, 0] : EuclideanPoint 3) ≠ 0 := by
    rw [cliffordHermiteWitness]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul]; exact (gaussian_pos _).ne'
  have := congrArg QuaternionAlgebra.re h0
  rw [Quaternion.re_smul, Quaternion.re_coe, QuaternionAlgebra.re_zero, smul_eq_mul] at this
  exact hx ((mul_eq_zero.1 this).resolve_left (cliffordHermiteWindow_pos σ _).ne')

/-- **The reconstruction (10) is false** as printed ([BDeSSqh, §4.2 and (10) in §6]) on every lattice
`P = Tℤ³`, `T > 0`, and for every `σ`: the bounded smooth signal `sin(2πx/T) sin(2πy/T)` has every
coefficient `L_j^σ(p)`, `p ∈ Tℤ³`, zero. -/
theorem not_forall_quaternionHermitePatternExpansion_printed {T : ℝ} (hT : 0 < T) (σ : ℝ) :
    ¬ ∀ L : EuclideanPoint 3 → Quaternion ℝ, ∀ x : EuclideanPoint 3,
      L x = ∑' j, ∑' p : cliffordHermiteLattice (m := 3) T,
        quaternionHermiteCoeff σ L j p *
          quaternionHermitePattern σ (cliffordHermiteLattice T) j (x - (p : EuclideanPoint 3)) := by
  intro h
  have hz : ∀ (n : ℕ) (p : cliffordHermiteLattice (m := 3) T),
      quaternionHermiteCoeff σ (fun x => (cliffordHermiteLatticeWitness T 0 1 x : Quaternion ℝ)) n p = 0 := by
    intro n p
    refine quaternionHermiteCoeff_eq_zero_of_symm 0 (fun y => ?_) (fun y => ?_) σ n
    · simp only [cliffordHermiteLatticeWitness, sin_lattice_add hT.ne' p.2, Pi.neg_apply, mul_neg,
        neg_div, Real.sin_neg, neg_mul, neg_neg]
    · simp only [cliffordHermiteLatticeWitness, sin_lattice_add hT.ne' p.2, coordReflection_apply,
        ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false, mul_neg, neg_div, Real.sin_neg, neg_mul]
  have h0 := h (fun x => (cliffordHermiteLatticeWitness T 0 1 x : Quaternion ℝ)) ![T / 4, T / 4, 0]
  simp only [hz, zero_mul, tsum_zero] at h0
  have := congrArg QuaternionAlgebra.re h0
  rw [Quaternion.re_coe, QuaternionAlgebra.re_zero, cliffordHermiteLatticeWitness] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [show 2 * π * (T / 4) / T = π / 2 by field_simp; ring, Real.sin_pi_div_two, mul_one] at this
  exact one_ne_zero this

/-- **[BDeSSqh, (10)], corrected: (6) at every grid point gives (10)** ("combining (5) and (6)"):
wherever the expansion (6) of the `ℍ`-valued signal holds at every `p ∈ P`, the translates of the
window sum to a nonzero weight, and the weight is `P`-periodic at `x` (a lattice,
`cliffordHermiteWeight_sub_lattice`), `L(x) = ∑_{p ∈ P} ∑_j L_j^σ(p) Q_j^σ(x − p)`. -/
theorem hasSum_quaternionHermiteCoeff_mul_pattern {σ : ℝ} {P : Set (EuclideanPoint 3)}
    {L : EuclideanPoint 3 → Quaternion ℝ} {x : EuclideanPoint 3}
    (h6 : ∀ p ∈ P, HasSum (fun j => quaternionHermiteCoeff σ L j p *
        star (quaternionHermiteFunction σ j (x - p))) (cliffordHermiteWindow σ (x - p) • L x))
    (hW : HasSum (fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint 3)))
      (cliffordHermiteWeight σ P x))
    (hW0 : cliffordHermiteWeight σ P x ≠ 0)
    (hper : ∀ p ∈ P, cliffordHermiteWeight σ P (x - p) = cliffordHermiteWeight σ P x) :
    HasSum (fun p : P => ∑' j, quaternionHermiteCoeff σ L j p *
        quaternionHermitePattern σ P j (x - (p : EuclideanPoint 3))) (L x) := by
  have hterm : ∀ p : P, ∑' j, quaternionHermiteCoeff σ L j p *
      quaternionHermitePattern σ P j (x - (p : EuclideanPoint 3)) =
        ((cliffordHermiteWeight σ P x)⁻¹ * cliffordHermiteWindow σ (x - (p : EuclideanPoint 3))) • L x := by
    intro p
    simp only [quaternionHermitePattern, hper p p.2, mul_smul_comm]
    rw [((h6 p p.2).const_smul (cliffordHermiteWeight σ P x)⁻¹).tsum_eq, smul_smul]
  simp only [hterm]
  have h := hW.mul_left ((cliffordHermiteWeight σ P x)⁻¹)
  rw [inv_mul_cancel₀ hW0] at h
  simpa using h.smul_const (L x)

/-! ## Analysis of a pure quaternion-valued signal -/

/-- **The polynomial `B_N`** of [BDeSSqh, §4.3]: `H_{2N+1}(x) = B_N(|x|²) x`. -/
def quaternionHermiteOddPoly (N : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (hermiteCoeff 3 1 N i * (-1) ^ i) * Polynomial.X ^ i

theorem eval_quaternionHermiteOddPoly (N : ℕ) (t : ℝ) :
    (quaternionHermiteOddPoly N).eval t = hermiteRadialProfile 3 (2 * N + 1) t := by
  rw [quaternionHermiteOddPoly, hermiteRadialProfile, show (2 * N + 1) / 2 = N by omega,
    show (2 * N + 1) % 2 = 1 by omega]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, neg_pow t, mul_assoc]

/-- **[BDeSSqh, §4.3]**: `H_{2N+1}(x) = B_N(|x|²) x`, `B_N` a scalar polynomial of degree `N` in `|x|²`. -/
theorem quaternionHermite_two_mul_add_one (N : ℕ) :
    (quaternionHermiteOddPoly N).natDegree = N ∧ ∀ x : EuclideanPoint 3,
      quaternionHermite (2 * N + 1) x = (quaternionHermiteOddPoly N).eval (euclideanNormSq x) • pureQuaternion x := by
  refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_), fun x => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  · simp only [quaternionHermiteOddPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single N (fun i _ hiN => by simp [hiN.symm])
      (fun h => absurd (Finset.self_mem_range_succ N) h)]
    simp [hermiteCoeff]
  · rw [(quaternionHermite_eq_smul_of_odd (odd_two_mul_add_one N) x).1, eval_quaternionHermiteOddPoly]

/-- **[BDeSSqh, §4.3]**, the filter functions of odd order:
`D_{2N+1}^σ(x) = −2^{3/2}/(σ³γ_{2N+1}) H_{2N+1}(√2x/σ) exp(−|x|²/σ²)
= −4/(σ⁴γ_{2N+1}) exp(−|x|²/σ²) B_N(√2|x|/σ) x = D̃_{2N+1}^σ(x) x`. -/
theorem quaternionHermiteFilter_two_mul_add_one {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ (2 * N + 1) x =
        (-(2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) *
          Real.exp (-euclideanNormSq x / σ ^ 2)) • quaternionHermite (2 * N + 1) ((√2 / σ) • x) ∧
      quaternionHermiteFilter σ (2 * N + 1) x =
        (-(4 / (σ ^ 4 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) * Real.exp (-euclideanNormSq x / σ ^ 2) *
          (quaternionHermiteOddPoly N).eval (euclideanNormSq ((√2 / σ) • x))) • pureQuaternion x := by
  have h1 : quaternionHermiteFilter σ (2 * N + 1) x =
      (-(2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) *
        Real.exp (-euclideanNormSq x / σ ^ 2)) • quaternionHermite (2 * N + 1) ((√2 / σ) • x) := by
    rw [quaternionHermiteFilter_eq]
    congr 1
    rw [pow_succ, pow_mul]
    norm_num
    ring
  refine ⟨h1, ?_⟩
  rw [h1, (quaternionHermite_two_mul_add_one N).2, pureQuaternion_smul, smul_smul, smul_smul]
  congr 1
  have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) * √2 = 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]; norm_num
  rw [← h32]
  field_simp

/-- The scalar factor `D̃_{2N+1}^σ`, a function of `|x|²`. -/
def quaternionHermiteOddFilterFactor (σ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  -(4 / (σ ^ 4 * cliffordHermiteTransformConst 3 (2 * N + 1) 0)) * Real.exp (-t / σ ^ 2) *
    (quaternionHermiteOddPoly N).eval (2 / σ ^ 2 * t)

/-- **[BDeSSqh, §4.3]**: `D_{2N+1}^σ(x) = D̃_{2N+1}^σ(x) x`, `D̃` depending on `|x|²` only. -/
theorem quaternionHermiteFilter_eq_factor_smul {σ : ℝ} (hσ : 0 < σ) (N : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ (2 * N + 1) x =
      quaternionHermiteOddFilterFactor σ N (euclideanNormSq x) • pureQuaternion x := by
  rw [(quaternionHermiteFilter_two_mul_add_one hσ N x).2, quaternionHermiteOddFilterFactor,
    euclideanNormSq_smul, div_pow, Real.sq_sqrt zero_le_two]

/-- **[BDeSSqh, §4.3]**: the coefficient of odd order of an `ℍ^{(p)}`-valued signal
`L = f e₁ + g e₂ + h e₁₂` splits into a scalar and a pure quaternion part:
`L_{2N+1}^σ(p) = ∫ L(x) D(p − x) = ∫ D̃(p − x) L(x)(p − x)
= −∫ D̃(p − x)⟨L(x), p − x⟩ + ∫ D̃(p − x) [L(x) × (p − x)]`. -/
theorem quaternionHermiteCoeff_two_mul_add_one_split {σ : ℝ} (hσ : 0 < σ) (N : ℕ)
    (l : EuclideanPoint 3 → EuclideanPoint 3) (p : EuclideanPoint 3)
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
          pureQuaternion (crossProduct (l x) (p - x)) := by
  have hpt : ∀ x, pureQuaternion (l x) * quaternionHermiteFilter σ (2 * N + 1) (p - x) =
      quaternionHermiteOddFilterFactor σ N (euclideanNormSq (p - x)) •
        (pureQuaternion (l x) * pureQuaternion (p - x)) := fun x => by
    rw [quaternionHermiteFilter_eq_factor_smul hσ, mul_smul_comm]
  have hsplit : ∀ x, pureQuaternion (l x) * quaternionHermiteFilter σ (2 * N + 1) (p - x) =
      -(((quaternionHermiteOddFilterFactor σ N (euclideanNormSq (p - x)) * (l x ⬝ᵥ (p - x)) : ℝ) :
        Quaternion ℝ)) + quaternionHermiteOddFilterFactor σ N (euclideanNormSq (p - x)) •
          pureQuaternion (crossProduct (l x) (p - x)) := fun x => by
    rw [hpt, pureQuaternion_mul_eq_cross, smul_add, smul_neg, ← Quaternion.coe_mul_eq_smul,
      Quaternion.coe_mul]
  set D := fun x => pureQuaternion (l x) * quaternionHermiteFilter σ (2 * N + 1) (p - x)
  have hreq : ∀ x, (D x).re = -(quaternionHermiteOddFilterFactor σ N (euclideanNormSq (p - x)) *
      (l x ⬝ᵥ (p - x))) := fun x => by
    simp only [D, hsplit]; simp [pureQuaternion]
  have hA : Integrable fun x => (((D x).re : ℝ) : Quaternion ℝ) :=
    quaternionCoeLinearIsometry.toContinuousLinearMap.integrable_comp
      ((LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ))).integrable_comp hint)
  have hB : Integrable fun x => D x - (((D x).re : ℝ) : Quaternion ℝ) := hint.sub hA
  refine ⟨quaternionHermiteCoeff_eq_integral_filter σ _ _ p, integral_congr_ae (Filter.Eventually.of_forall hpt), ?_⟩
  have hsum : ∫ x, D x = (∫ x, (((D x).re : ℝ) : Quaternion ℝ)) + ∫ x, (D x - (((D x).re : ℝ) : Quaternion ℝ)) := by
    rw [← integral_add hA hB]; simp
  change ∫ x, D x = _
  rw [hsum, integral_coe_quaternion]
  simp only [hreq, integral_neg, Quaternion.coe_neg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [D]
  rw [hsplit x]
  exact add_sub_cancel_left _ _

/-! ## Comparison with the `ℍ`-Hermite CWT -/

/-- **[BDeSSqh, §6]**: `L_n^σ(p) = ∫ L(x) D_n^σ(p − x) dV(x)
= 2^{3/2}/(σ³γ_n) ∫ L(x) H_n(√2(x − p)/σ) exp(−|x − p|²/σ²) dV(x)`. -/
theorem quaternionHermiteCoeff_eq_exp (σ : ℝ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ L n p =
      (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ x, Real.exp (-euclideanNormSq (x - p) / σ ^ 2) • (L x * quaternionHermite n ((√2 / σ) • (x - p))) := by
  simp only [quaternionHermiteCoeff, cliffordHermiteWindow_sq]

/-- **[BDeSSqh, (9)]**, corrected: `L_n^{√2μ}(p) = 1/(μ³γ_n) ∫ L(x) H_n((x − p)/μ) exp(−|x − p|²/(2μ²)) dV(x)`. -/
theorem quaternionHermiteCoeff_sqrt_two_mul {μ : ℝ} (hμ : 0 < μ) (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ)
    (p : EuclideanPoint 3) :
    quaternionHermiteCoeff (√2 * μ) L n p =
      (1 / (μ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
        ∫ x, Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) • (L x * quaternionHermite n (μ⁻¹ • (x - p))) := by
  have hs : (√2 : ℝ) ≠ 0 := by positivity
  rw [quaternionHermiteCoeff_eq_exp]
  have h1 : √2 / (√2 * μ) = μ⁻¹ := by field_simp
  have h2 : (√2 * μ) ^ 2 = 2 * μ ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have h3 : (2 : ℝ) ^ ((3 : ℝ) / 2) / ((√2 * μ) ^ 3 * cliffordHermiteTransformConst 3 n 0) =
      1 / (μ ^ 3 * cliffordHermiteTransformConst 3 n 0) := by
    have : (2 : ℝ) ^ ((3 : ℝ) / 2) = √2 ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    rw [this, mul_pow]
    have := (cliffordHermiteTransformConst_pos (m := 3) (by norm_num) n 0).ne'
    field_simp
  rw [h1, h2, h3]

/-- `L_n^{√2}(0) = 1` for the constant signal `1` and `n = 0`. -/
theorem quaternionHermiteCoeff_one_zero {σ : ℝ} (hσ : 0 < σ) (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ (fun _ => 1) 0 p = 1 := by
  have h := eq_quaternionHermiteCoeff_of_eq_sum (L := fun _ => 1) (p := p) hσ {0} (fun _ => 1)
    (fun x => by
      simp only [Finset.sum_singleton, one_mul, quaternionHermiteFunction, Quaternion.star_smul,
        (quaternionHermite_le_four _).1, star_one]) (Finset.mem_singleton_self 0)
  exact h.symm

/-- **[BDeSSqh, (9)]**, as printed — refuted: with `exp(−|x − p|/(2μ²))` in place of
`exp(−|x − p|²/(2μ²))`, the formula fails for the constant signal `1`, `n = 0`, `p = 0`: its right
side scales like `μ³` while `L_0^{√2μ}(0) = 1`. -/
theorem not_forall_quaternionHermiteCoeff_sqrt_two_mul_printed :
    ¬ ∀ μ : ℝ, 0 < μ → ∀ (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3),
      quaternionHermiteCoeff (√2 * μ) L n p =
        (1 / (μ ^ 3 * cliffordHermiteTransformConst 3 n 0)) •
          ∫ x, Real.exp (-euclideanNorm (x - p) / (2 * μ ^ 2)) • (L x * quaternionHermite n (μ⁻¹ • (x - p))) := by
  intro h
  set γ := cliffordHermiteTransformConst 3 0 0
  have hγ : γ ≠ 0 := (cliffordHermiteTransformConst_pos (m := 3) (by norm_num) 0 0).ne'
  set K : Quaternion ℝ := ∫ y : EuclideanPoint 3, Real.exp (-euclideanNorm y / 2) • (1 : Quaternion ℝ)
  have hval : ∀ μ : ℝ, 0 < μ → (1 : Quaternion ℝ) = (1 / (μ ^ 3 * γ)) • ((μ ^ 2) ^ 3 • K) := by
    intro μ hμ
    have e := h μ hμ (fun _ => 1) 0 0
    rw [quaternionHermiteCoeff_one_zero (by positivity)] at e
    rw [e]
    congr 1
    simp only [sub_zero, one_mul, (quaternionHermite_le_four _).1]
    have hs := Measure.integral_comp_smul (μ := volume) (fun y : EuclideanPoint 3 =>
      Real.exp (-euclideanNorm y / 2) • (1 : Quaternion ℝ)) (μ ^ 2)⁻¹
    rw [Module.finrank_fin_fun, abs_of_pos (by positivity), inv_pow, inv_inv] at hs
    rw [← hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    congr 2
    rw [euclideanNorm, euclideanNorm, euclideanNormSq_smul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
    field_simp
  have h1 := hval 1 one_pos
  have h2 := hval 2 two_pos
  simp only [one_pow, one_mul, smul_smul] at h1 h2
  rw [show (1 / γ * 1 : ℝ) = 1 / γ by ring] at h1
  have h3 : (1 : Quaternion ℝ) = (8 : ℝ) • (1 : Quaternion ℝ) := by
    calc (1 : Quaternion ℝ) = (1 / (2 ^ 3 * γ) * (2 ^ 2) ^ 3) • K := h2
      _ = (8 : ℝ) • ((1 / γ) • K) := by rw [smul_smul]; congr 1; field_simp; norm_num
      _ = (8 : ℝ) • (1 : Quaternion ℝ) := by rw [← h1]
  have := congrArg QuaternionAlgebra.re h3
  simp at this

/-- `ψ_n^{a,b}(x) = a^{−3/2} exp(−|x − b|²/(2a²)) H_n((x − b)/a)`. -/
theorem quaternionHermiteWaveletFamily_eq (n : ℕ) (a : ℝ) (b x : EuclideanPoint 3) :
    quaternionHermiteWaveletFamily n a b x =
      (a ^ (-(3 : ℝ) / 2) * Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2))) •
        quaternionHermite n (a⁻¹ • (x - b)) := by
  rw [quaternionHermiteWaveletFamily, quaternionHermiteWavelet, smul_smul, euclideanNormSq_smul]
  congr 3
  ring

/-- **[BDeSSqh, §6]**, comparing (7) and (9): `σ = √2μ` plays the role of the dilation `a = μ`, `p`
that of the translation `b` and the filters `D_n^σ(p − x)` that of the wavelets:
`L_n^{√2μ}(p) = μ^{−3/2} γ_n^{−1} \overline{F_n(μ, p)}` for `F = L̄`. -/
theorem quaternionHermiteCoeff_sqrt_two_mul_eq_star_quaternionHermiteCWT {μ : ℝ} (hμ : 0 < μ)
    (L : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (p : EuclideanPoint 3) :
    quaternionHermiteCoeff (√2 * μ) L n p =
      (μ ^ ((3 : ℝ) / 2) * cliffordHermiteTransformConst 3 n 0)⁻¹ •
        star (quaternionHermiteCWT (fun x => star (L x)) n μ p) := by
  rw [quaternionHermiteCoeff_sqrt_two_mul hμ, quaternionHermiteCWT, ← integral_star_quaternion]
  simp only [star_mul, star_star, quaternionHermiteWaveletFamily_eq, mul_smul_comm, mul_smul]
  rw [integral_smul, smul_smul]
  congr 1
  have hγ := (cliffordHermiteTransformConst_pos (m := 3) (by norm_num) n 0).ne'
  have h3 : μ ^ 3 = μ ^ ((3 : ℝ) / 2) * μ ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hμ, ← Real.rpow_natCast]; norm_num
  rw [h3]
  field_simp
  rw [← Real.rpow_add hμ]; norm_num

end CliffordAnalysis
