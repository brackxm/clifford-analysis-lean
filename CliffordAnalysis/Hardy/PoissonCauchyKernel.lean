/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBall

/-!
# The Poisson kernel of the ball from the inner and outer Cauchy kernels

[BVA89, Lemma 3.1]: on `ℝᵐ` with `E(z) = z̄/|z|ᵐ = −z/|z|ᵐ`, for `0 < |x| < 1`, `|y| = 1` and
`x* = x/|x|²`,

`P(x, y) = (1 − |x|²)/|x − y|ᵐ = E(y − x) y − |x|^{2−m} E(y − x*) y`

(`algebraMap_poisson_eq_sub`): `E(y − x) y = (xy + 1)/|x − y|ᵐ` and, as `|y − x*| = |x − y|/|x|`,
`|x|^{2−m} E(y − x*) y = (xy + |x|²)/|x − y|ᵐ`.

With the Poisson integral `P[F]` (`ballPoissonIntegral`) and the Cauchy integral `C[F]`
(`ballCauchyIntegral`) of a density on the sphere, and the class `L⁺` of integrable densities whose
Cauchy integral vanishes outside the closed ball (`IsBallHardyPlus`), Lemma 3.1 gives
`P[F] = C[F]` in the open ball for `F ∈ L⁺` (`ballPoissonIntegral_eq_ballCauchyIntegral`,
[BVA89, Theorem 3.5]: `H_p^{(2)} = H_p^{(4)}`): the kernels are continuous on the sphere, so both
integrals split, `P[F](x) = C[F](x) − |x|^{2−m}C[F](x*)` for every integrable `F` and `x ≠ 0` off the
sphere (`ballPoissonIntegral_eq_sub`), and the outer term is `C[F](x*) = 0`.

The paper's own statements: `Literature/BrackxVanAcker1989HardySpaces.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝔢" => euclideanSpaceEquiv m

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

theorem ι_mul_ι_self_of_euclideanNormSq_eq_one {y : EuclideanPoint m}
    (hy : euclideanNormSq y = 1) : ιₘ y * ιₘ y = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar]
  have h : euclideanQuadraticForm m y = -euclideanNormSq y := by
    simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
      euclideanNormSq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, hy, map_neg, map_one]

/-- `|y − x/|x|²| = |x − y|/|x|` for `|y| = 1`. -/
theorem euclideanNorm_sub_inv_smul {x y : EuclideanPoint m} (hx : x ≠ 0)
    (hy : euclideanNormSq y = 1) :
    euclideanNorm (y - (euclideanNormSq x)⁻¹ • x) = euclideanNorm (x - y) / euclideanNorm x := by
  set e := euclideanSpaceEquiv m
  set X := e.symm x
  set Y := e.symm y
  have hX : X ≠ 0 := by simpa [X] using hx
  have hn : ∀ z : EuclideanPoint m, euclideanNorm z = ‖e.symm z‖ := fun z =>
    (norm_euclideanSpaceEquiv_symm z).symm
  have hs : euclideanNormSq x = ‖X‖ ^ 2 := by rw [← sq_euclideanNorm, hn]
  have hY : ‖Y‖ = 1 := by
    have h := sq_euclideanNorm y
    rw [hy, hn] at h
    nlinarith [norm_nonneg Y]
  rw [hn, hn, hn, map_sub, map_sub, map_smul, hs]
  have hXp : 0 < ‖X‖ := norm_pos_iff.2 hX
  rw [eq_div_iff hXp.ne', ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) hXp.le),
    ← Real.sqrt_sq (norm_nonneg (X - Y))]
  congr 1
  rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, inner_smul_right, hY,
    Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < ‖X‖ ^ 2)]
  rw [real_inner_comm]
  field_simp
  ring

/-- **[BVA89, Lemma 3.1]**: for `0 < |x| < 1` and `|y| = 1`, with `E(z) = −z/|z|ᵐ` and
`x* = x/|x|²`, `P(x, y) = E(y − x) y − |x|^{2−m} E(y − x*) y`; the identity holds for every
`x ≠ 0` off the sphere. -/
theorem algebraMap_poisson_eq_sub {x y : EuclideanPoint m} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x ≠ 1) (hy : euclideanNormSq y = 1) :
    algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (x - y) ^ m) =
      (euclideanNorm (y - x) ^ m)⁻¹ • (ιₘ (x - y) * ιₘ y) -
        (euclideanNormSq x / euclideanNorm x ^ m) •
          ((euclideanNorm (y - (euclideanNormSq x)⁻¹ • x) ^ m)⁻¹ •
            (ιₘ ((euclideanNormSq x)⁻¹ • x - y) * ιₘ y)) := by
  set sx := euclideanNormSq x with hsx
  set r := euclideanNorm x
  set N := euclideanNorm (x - y) with hNdef
  have hpos : ∀ z : EuclideanPoint m, z ≠ 0 → 0 < euclideanNorm z := fun z hz => by
    rw [← norm_euclideanSpaceEquiv_symm]
    exact norm_pos_iff.2 (by simpa using hz)
  have hr : 0 < r := hpos x hx
  have hsr : sx = r ^ 2 := (sq_euclideanNorm x).symm
  have hN : 0 < N :=
    hpos _ (sub_ne_zero.2 fun h => hx1 (by rw [hsx, h, hy]))
  have hyy := ι_mul_ι_self_of_euclideanNormSq_eq_one hy
  rw [euclideanNorm_sub_comm y x, euclideanNorm_sub_inv_smul hx hy, map_sub, map_sub, sub_mul,
    sub_mul, hyy, map_smul, smul_mul_assoc, smul_smul]
  have hc : sx / r ^ m * ((N / r) ^ m)⁻¹ = sx / N ^ m := by
    rw [div_pow]
    field_simp
  rw [hc, Algebra.algebraMap_eq_smul_one]
  have hc2 : sx / N ^ m * sx⁻¹ = (N ^ m)⁻¹ := by
    rw [hsr]; field_simp
  rw [← hNdef]
  simp only [smul_sub, smul_smul, hc2]
  rw [sub_div, div_eq_mul_inv, one_mul, div_eq_mul_inv, sub_smul, mul_smul]
  module

/-! ## The Poisson and Cauchy integrals of a density on the sphere -/

/-- **The Poisson integral** `P[F](x) = ∫_{S^{m−1}} P(x, y) F(y) dσ(y)` [BVA89, Definition 1.2]. -/
def ballPoissonIntegral (F : unitSphere m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordCoordinates m :=
  ∫ u, ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m) • 𝔈 (F u) ∂sphereMeasure m

/-- **The Cauchy integral** `C[F](x) = ∫_{S^{m−1}} E(y − x) dΣ(y) F(y)`, `dΣ(y) = y dσ(y)`,
`E(z) = −z/|z|ᵐ` [BVA89, Definition 1.4]. -/
def ballCauchyIntegral (F : unitSphere m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordCoordinates m :=
  ∫ u, (euclideanNorm (𝔢 u - x) ^ m)⁻¹ • 𝔈 (ιₘ (x - 𝔢 u) * ιₘ (𝔢 u) * F u) ∂sphereMeasure m

/-- **The class `L⁺`** [BVA89, §1]: integrable densities whose Cauchy integral vanishes outside
the closed ball. -/
def IsBallHardyPlus (F : unitSphere m → EuclideanCliffordAlgebra m) : Prop :=
  Integrable (fun u => 𝔈 (F u)) (sphereMeasure m) ∧
    ∀ z : EuclideanPoint m, 1 < euclideanNormSq z → ballCauchyIntegral F z = 0

theorem integrable_cliffordMulCoord_of_continuous
    {k : unitSphere m → EuclideanCliffordCoordinates m} (hk : Continuous k)
    {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (fun u => 𝔈 (F u)) (sphereMeasure m)) :
    Integrable (fun u => cliffordMulCoord m (k u) (𝔈 (F u))) (sphereMeasure m) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  refine (hF.norm.const_mul (‖cliffordMulCoord m‖ * C)).mono'
    ((cliffordMulCoord m).continuous₂.comp_aestronglyMeasurable₂ hk.aestronglyMeasurable
      hF.aestronglyMeasurable) (.of_forall fun u => ?_)
  calc ‖cliffordMulCoord m (k u) (𝔈 (F u))‖ ≤ ‖cliffordMulCoord m‖ * ‖k u‖ * ‖𝔈 (F u)‖ :=
        (cliffordMulCoord m).le_opNorm₂ _ _
    _ ≤ ‖cliffordMulCoord m‖ * C * ‖𝔈 (F u)‖ := by
        gcongr; exact hC u (Set.mem_univ _)

theorem integrable_ballCauchyIntegrand {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (fun u => 𝔈 (F u)) (sphereMeasure m)) {z : EuclideanPoint m}
    (hz : euclideanNormSq z ≠ 1) :
    Integrable (fun u : unitSphere m => (euclideanNorm (𝔢 u - z) ^ m)⁻¹ •
      𝔈 (ιₘ (z - 𝔢 u) * ιₘ (𝔢 u) * F u)) (sphereMeasure m) := by
  set L : EuclideanPoint m →L[ℝ] EuclideanCliffordCoordinates m :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ιₘ)
  have hne : ∀ u : unitSphere m, euclideanNorm (𝔢 u - z) ≠ 0 := fun u h => by
    rw [← norm_euclideanSpaceEquiv_symm, norm_eq_zero, map_sub, sub_eq_zero] at h
    have h' : 𝔢 u = z := by
      have := congrArg 𝔢 h
      simpa using this
    exact hz (h' ▸ euclideanNormSq_euclideanSpaceEquiv u)
  have hk : Continuous fun u : unitSphere m => (euclideanNorm (𝔢 u - z) ^ m)⁻¹ •
      cliffordMulCoord m (L (z - 𝔢 u)) (L (𝔢 u)) := by
    have hc : Continuous fun u : unitSphere m => 𝔢 (u : EuclideanSpace ℝ (Fin m)) :=
      (𝔢).continuous.comp continuous_subtype_val
    refine ((continuous_euclideanNorm.comp (hc.sub continuous_const)).pow m |>.inv₀
      fun u => pow_ne_zero _ (hne u)).smul ?_
    exact (cliffordMulCoord m).continuous₂.comp₂ (L.continuous.comp (continuous_const.sub hc))
      (L.continuous.comp hc)
  refine (integrable_cliffordMulCoord_of_continuous hk hF).congr (.of_forall fun u => ?_)
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, cliffordMulCoord_apply, map_smul, smul_apply]

/-- `|x/|x|²|² = 1/|x|²`. -/
theorem euclideanNormSq_normSq_inv_smul (x : EuclideanPoint m) :
    euclideanNormSq ((euclideanNormSq x)⁻¹ • x) = (euclideanNormSq x)⁻¹ := by
  rcases eq_or_ne (euclideanNormSq x) 0 with h0 | h0
  · rw [h0, inv_zero, zero_smul]; simp [euclideanNormSq]
  rw [show euclideanNormSq ((euclideanNormSq x)⁻¹ • x) = (euclideanNormSq x)⁻¹ ^ 2 *
      euclideanNormSq x by
    simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]]
  rw [inv_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one]

/-- **[BVA89, Lemma 3.1] integrated**: for `F` integrable and `x ≠ 0` off the sphere,
`P[F](x) = C[F](x) − |x|^{2−m} C[F](x*)`, `x* = x/|x|²`. -/
theorem ballPoissonIntegral_eq_sub {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (fun u => 𝔈 (F u)) (sphereMeasure m)) {x : EuclideanPoint m} (hx0 : x ≠ 0)
    (hx : euclideanNormSq x ≠ 1) :
    ballPoissonIntegral F x = ballCauchyIntegral F x -
      (euclideanNormSq x / euclideanNorm x ^ m) •
        ballCauchyIntegral F ((euclideanNormSq x)⁻¹ • x) := by
  have hxs : euclideanNormSq ((euclideanNormSq x)⁻¹ • x) ≠ 1 := by
    rw [euclideanNormSq_normSq_inv_smul]; exact fun h => hx (inv_eq_one.1 h)
  have h1 := integrable_ballCauchyIntegrand hF (z := x) hx
  have h2 := integrable_ballCauchyIntegrand hF (z := (euclideanNormSq x)⁻¹ • x) hxs
  have h2' : Integrable (fun u : unitSphere m => (euclideanNormSq x / euclideanNorm x ^ m) •
      ((euclideanNorm (𝔢 u - (euclideanNormSq x)⁻¹ • x) ^ m)⁻¹ •
        𝔈 (ιₘ ((euclideanNormSq x)⁻¹ • x - 𝔢 u) * ιₘ (𝔢 u) * F u))) (sphereMeasure m) :=
    h2.smul (euclideanNormSq x / euclideanNorm x ^ m)
  have hpt : ∀ u : unitSphere m,
      ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m) • 𝔈 (F u) =
        (euclideanNorm (𝔢 u - x) ^ m)⁻¹ • 𝔈 (ιₘ (x - 𝔢 u) * ιₘ (𝔢 u) * F u) -
          (euclideanNormSq x / euclideanNorm x ^ m) •
            ((euclideanNorm (𝔢 u - (euclideanNormSq x)⁻¹ • x) ^ m)⁻¹ •
              𝔈 (ιₘ ((euclideanNormSq x)⁻¹ • x - 𝔢 u) * ιₘ (𝔢 u) * F u)) := fun u => by
    have hL := algebraMap_poisson_eq_sub hx0 hx (euclideanNormSq_euclideanSpaceEquiv u)
    calc ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m) • 𝔈 (F u)
        = 𝔈 (algebraMap ℝ _ ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 u) ^ m) * F u) := by
          rw [← Algebra.smul_def, map_smul]
      _ = _ := by
          rw [hL, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul,
            map_smul, map_smul]
  rw [ballPoissonIntegral, integral_congr_ae (.of_forall hpt), integral_sub h1 h2',
    integral_smul]
  rfl

/-- **[BVA89, Theorem 3.5]**: `H_p^{(2)} = H_p^{(4)}`: for `F ∈ L⁺` the Poisson integral and the
Cauchy integral of `F` agree in the open unit ball. -/
theorem ballPoissonIntegral_eq_ballCauchyIntegral {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : IsBallHardyPlus F) {x : EuclideanPoint m} (hx : euclideanNormSq x < 1) :
    ballPoissonIntegral F x = ballCauchyIntegral F x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · refine integral_congr_ae (.of_forall fun u => ?_)
    have hu := euclideanNormSq_euclideanSpaceEquiv u
    have hn : euclideanNorm (𝔢 u) = 1 := by
      rw [euclideanNorm, hu, Real.sqrt_one]
    have hn' : euclideanNorm (-𝔢 u) = 1 := by
      rw [← zero_sub, euclideanNorm_sub_comm, sub_zero, hn]
    simp only [zero_sub, sub_zero, hn, hn', one_pow, inv_one, one_smul, map_neg, neg_mul,
      ι_mul_ι_self_of_euclideanNormSq_eq_one hu, neg_neg, one_mul]
    simp [euclideanNormSq]
  have hs0 : 0 < euclideanNormSq x := by
    rw [← sq_euclideanNorm]
    have : 0 < euclideanNorm x := by
      rw [← norm_euclideanSpaceEquiv_symm]; exact norm_pos_iff.2 (by simpa using hx0)
    positivity
  have hxs : 1 < euclideanNormSq ((euclideanNormSq x)⁻¹ • x) := by
    rw [euclideanNormSq_normSq_inv_smul]; exact one_lt_inv_iff₀.2 ⟨hs0, hx⟩
  rw [ballPoissonIntegral_eq_sub hF.1 hx0 hx.ne, hF.2 _ hxs, smul_zero, sub_zero]

end CliffordAnalysis
