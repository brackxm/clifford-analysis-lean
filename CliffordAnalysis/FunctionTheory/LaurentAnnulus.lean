/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBall
public import CliffordAnalysis.FunctionTheory.LaurentKernelEstimate
public import CliffordAnalysis.Harmonic.MonogenicSingularity

/-!
# The Laurent series in an annulus

[BDS82, 12.2.2, p. 90], `n + 1 ≥ 3`: a function monogenic on the annulus `R₁ < |x| < R₂` is there the sum
of a series of inner spherical monogenics `A_k(x)` and a series of outer ones `x B_k(x)/|x|^{n+1+2k}`,
`A_k`, `B_k` homogeneous monogenic of degree `k` (`exists_hasSum_laurent_open_annulus`); both series
converge normally on every sphere inside, and the coefficients are unique (`laurent_coeff_unique`).

## The argument

By the Cauchy integral formula on the annulus (`Harmonic/CauchyBall.lean`),
`f(x) = ∫_{|y|=R₂} E(y − x) dσ_y f(y) − ∫_{|y|=R₁} E(y − x) dσ_y f(y)`. Each flux is, after scaling the sphere to
the unit sphere, the Cauchy transform `∫ (1 + x' η) g(η)/(σ |x' − η|^{n+1}) dσ(η)` of `g = f(R ·)` at
`x' = x/R` (`ballFluxMul_eq_sphereIntegral`, from `R^n E(Rη − ρω) η = (1 + (ρ/R) ω η)/(σ |(ρ/R) ω − η|^{n+1})`,
`pow_smul_fundamentalSolution_mul_ι`), whose series inside and outside the unit ball
[DSS92, II.1.6.2] are `exists_hasSum_sphereIntegral_cauchyKernel_mul` and
`exists_hasSum_sphereIntegral_cauchyKernel_mul_outer`; homogeneity rescales the terms
(`exists_hasSum_laurent_annulus`, for `f` monogenic near a closed annulus). The terms are bounded on
the sphere `|x| = ρ` by `ρᵏ √(dim H_k/σ) ‖f‖` and `ρ^{−(n+k)} √(dim H_{k+1}/σ) ‖f‖`
(`Spherical/SupBound.lean`), which makes the series normally convergent there. Uniqueness: paired
with `A_j|_S` and with `(x B_j)|_S` termwise (`hasSum_sphereScalarInner`), a vanishing series leaves
`ρʲ ‖A_j|_S‖²` and `ρ^{−(n+j)} ‖(x B_j)|_S‖²`, the spaces `M_k|_S` and `(x M_k)|_S` being mutually
orthogonal (`laurent_coeff_eq_zero`). On the open annulus the expansions on the closed sub-annuli
therefore agree.

## Consequences

* the Laurent series about an isolated singular point [BDS82, 12.3.2, p. 94] and outside a ball
  [DSS92, II.1.6.4, Theorem 2] (`exists_hasSum_laurent_punctured_ball`, `exists_hasSum_laurent_punctured`,
  `exists_hasSum_laurent_exterior`);
* finite Laurent series under a growth bound [BDS82, 12.3.10, p. 98] (`exists_laurent_finite_of_growth`), and poles
  by growth [BDS82, 12.3.2, 12.3.9] (`laurent_outer_eq_zero_of_norm_le`);
* the residue as a flux [BDS82, 12.4.1, p. 100], `∫_{|y|=r} dσ_y f(y) = −σ(S^n) B₀` (`ballFluxMul_one_eq_residue`),
  at a simple pole as the limit of `|x|^{n−1} x f(x)` [BDS82, 12.4.2, p. 101] (`tendsto_residue_of_norm_le`), at a pole
  of order `p + 1` as the limit of `(d/dt)^p [t^{p+n−1} x f(x)]` along rays (`tendsto_iteratedDeriv_residue`), the
  removable singularity at infinity (`exists_tendsto_cocompact_of_norm_le`, `eq_add_singular_parts_of_norm_le`), and
  the sum of the residues [BDS82, 12.4.3, p. 101] (`ballFluxMul_one_eq_sum_residues`);
* a pole need not explode [BDS82, 12.3.13, p. 100] (`exists_pole_eq_zero_on_axis`), and the regular part at a pole
  is monogenic across it [BDS82, 12.3.5, p. 95] (`exists_regular_part_of_norm_le`,
  `exists_regular_part_of_norm_le_center`), by the removable singularity
  theorem (`Harmonic/MonogenicSingularity.lean`), so that subtracting the singular parts at finitely many poles
  leaves an entire function (`exists_entire_add_singular_parts`), and with a limit at infinity a constant: partial
  fractions (`eq_add_singular_parts_of_tendsto`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- The Cauchy kernel against the normal on the sphere of radius `R`, at `x = ρω`:
`R^n E(Rη − ρω) η = (1 + (ρ/R) ω η)/(σ |(ρ/R) ω − η|^{n+1})`. -/
theorem pow_smul_fundamentalSolution_mul_ι {R : ℝ} (hR : 0 < R) (ρ : ℝ)
    (ω η : unitSphere (n + 1)) :
    R ^ n • (fundamentalSolution (n + 1) (R • 𝔢 η - 𝔢 (ρ • (ω : EuclideanSpace ℝ (Fin (n + 1))))) *
      ι (𝔢 η)) =
      ((sphereMeasure (n + 1)).real univ *
        ‖(ρ / R) • (ω : EuclideanSpace ℝ (Fin (n + 1))) - η‖ ^ (n + 1))⁻¹ •
        (1 + (ρ / R) • (ι (𝔢 ω) * ι (𝔢 η))) := by
  have hz : R • 𝔢 η - 𝔢 (ρ • (ω : EuclideanSpace ℝ (Fin (n + 1)))) =
      R • 𝔢 ((η : EuclideanSpace ℝ (Fin (n + 1))) - (ρ / R) • (ω : EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [map_sub, map_smul, map_smul, smul_sub, smul_smul, mul_div_cancel₀ _ hR.ne']
  have hRp : R ^ n * R ^ (1 - ((n + 1 : ℕ) : ℝ)) = 1 := by
    rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring, Real.rpow_neg hR.le,
      Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero n hR.ne')]
  rw [hz, fundamentalSolution, cauchyKernel_smul hR, smul_smul, smul_mul_assoc, cauchyKernel_sub_mul_ι]
  simp only [smul_smul, ← neg_smul]
  congr 1
  rw [mul_inv]
  linear_combination ((sphereMeasure (n + 1)).real univ)⁻¹ *
    (‖(ρ / R) • (ω : EuclideanSpace ℝ (Fin (n + 1))) - η‖ ^ (n + 1))⁻¹ * hRp

/-- The data `η ↦ f(Rη)` on the unit sphere, as a class in `L²(S^n; Cl_{0,n+1})`. -/
def sphereDataL2 {R : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u)) :
    CliffordSphereL2 (n + 1) :=
  sphereContinuousL2 (n + 1) ⟨_, hf⟩

theorem sphereL2Clifford_sphereDataL2_ae_eq {R : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u)) :
    sphereL2Clifford (sphereDataL2 hf) =ᵐ[sphereMeasure (n + 1)] fun u => f (R • 𝔢 u) := by
  filter_upwards [sphereContinuousL2_ae_eq (n := n + 1) ⟨_, hf⟩] with u hu
  have h := congrFun (sphereCoordinates_sphereL2Clifford (sphereDataL2 hf)) u
  rw [sphereDataL2, hu] at h
  simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousMap.coe_mk, sphereCoordinates_apply,
    cliffordCoordinates_apply] at h
  exact (euclideanCliffordCoordinateEquiv (n + 1)).injective h

/-- The `L²` norm of the data is bounded by its supremum. -/
theorem norm_sphereDataL2_le {R : ℝ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ u : unitSphere (n + 1), ‖cliffordCoordinates f (R • 𝔢 u)‖ ≤ M) :
    ‖sphereDataL2 hf‖ ≤ ‖sphereContinuousL2 (n + 1)‖ * M :=
  ((sphereContinuousL2 (n + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousMap.norm_le _ hM0).2 hM) (norm_nonneg _))

/-- **The flux through a sphere is the Cauchy transform of the data** [DSS92, II.1.6.2]: at `x = ρω`,
`∫_{|y|=R} E(y − x) dσ_y f(y) = ∫ (1 + (ρ/R) ω η) f(Rη)/(σ |(ρ/R) ω − η|^{n+1}) dσ(η)`. -/
theorem ballFluxMul_eq_sphereIntegral {R : ℝ} (hR : 0 < R) (ρ : ℝ) (ω : unitSphere (n + 1))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u)) :
    ballFluxMul 0 R (fun y => fundamentalSolution (n + 1)
      (y - 𝔢 (ρ • (ω : EuclideanSpace ℝ (Fin (n + 1)))))) f =
      𝔈 (sphereIntegral fun η : unitSphere (n + 1) =>
        (((sphereMeasure (n + 1)).real univ *
          ‖(ρ / R) • (ω : EuclideanSpace ℝ (Fin (n + 1))) - η‖ ^ (n + 1))⁻¹ •
          (1 + (ρ / R) • (ι (𝔢 ω) * ι (𝔢 η)))) * sphereL2Clifford (sphereDataL2 hf) η) := by
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, ballFluxMul]
  refine integral_congr_ae ?_
  filter_upwards [sphereL2Clifford_sphereDataL2_ae_eq hf] with η hη
  rw [sphereCoordinates_apply, hη, cliffordCoordinates_apply, zero_add, ← map_smul, ← smul_mul_assoc,
    pow_smul_fundamentalSolution_mul_ι hR ρ ω η]

/-- `A(ρω) = ρᵏ A(ω)` for `A` homogeneous of degree `k`. -/
theorem realize_smul_eq_smul_sphereRestrict {k : ℕ} {A : CliffordPolynomial (n + 1)}
    (hA : A ∈ homogeneousCliffordSubmodule (n + 1) k) (ρ : ℝ) (ω : unitSphere (n + 1)) :
    cliffordPolynomialRealize (n + 1) A (ρ • 𝔢 ω) = ρ ^ k • sphereRestrict (n + 1) A ω := by
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hA, sphereRestrict_apply]

/-- The outer term at `ρω` is `ρ^{−(n+k)} (x B)(ω)`. -/
theorem outerTerm_eq {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousCliffordSubmodule (n + 1) k) {ρ : ℝ} (hρ : 0 < ρ) (ω : unitSphere (n + 1)) :
    (euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
      (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) B (ρ • 𝔢 ω)) =
      (ρ ^ (n + k))⁻¹ • sphereRestrict (n + 1) (polynomialPosition B) ω := by
  rw [euclideanNorm_smul_euclideanSpaceEquiv hρ.le, cliffordPolynomialRealize_smul_of_mem_homogeneous hB,
    map_smul, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothPosition, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  have hρ0 := hρ.ne'
  field_simp
  ring

/-- The inner terms on the sphere of radius `ρ`: `|A(ρω)| ≤ ρᵏ √(dim H_k/σ) ‖A|_S‖` for `A ∈ M_k`. -/
theorem norm_realize_smul_le {k : ℕ} {A : CliffordPolynomial (n + 1)}
    (hA : A ∈ homogeneousMonogenicSubmodule (n + 1) k) {ρ : ℝ} (hρ : 0 ≤ ρ) (ω : unitSphere (n + 1)) :
    ‖𝔈 (cliffordPolynomialRealize (n + 1) A (ρ • 𝔢 ω))‖ ≤
      ρ ^ k * (sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) A‖) := by
  have hhar : A ∈ homogeneousHarmonicSubmodule (n + 1) k :=
    (mem_homogeneousHarmonicSubmodule _).2 ⟨((mem_homogeneousMonogenicSubmodule _).1 hA).1,
      homogeneousMonogenic_harmonic ⟨A, hA⟩⟩
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 hA).1,
    map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hρ k)]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 fun s => ?_) (pow_nonneg hρ k)
  rw [Real.norm_eq_abs]
  exact abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le hhar ω s

/-- The outer terms on the sphere of radius `ρ`: `|ρω B(ρω)|/ρ^{n+1+2k} ≤ ρ^{−(n+k)} √(dim H_{k+1}/σ) ‖(x B)|_S‖`. -/
theorem norm_outerTerm_le {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousMonogenicSubmodule (n + 1) k) {ρ : ℝ} (hρ : 0 < ρ) (ω : unitSphere (n + 1)) :
    ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
      (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) B (ρ • 𝔢 ω)))‖ ≤
      (ρ ^ (n + k))⁻¹ * (sphericalHarmonicSupConst (n + 1) (k + 1) *
        ‖sphereRestrictL2 (n + 1) (polynomialPosition B)‖) := by
  have hhomB := ((mem_homogeneousMonogenicSubmodule _).1 hB).1
  have hhar : polynomialPosition B ∈ homogeneousHarmonicSubmodule (n + 1) (k + 1) :=
    (mem_homogeneousHarmonicSubmodule _).2 ⟨polynomialPosition_mem_homogeneous hhomB,
      polynomialHarmonic_polynomialPosition hB⟩
  rw [outerTerm_eq hhomB hρ, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hρ.le _))]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 fun s => ?_) (inv_nonneg.2 (pow_nonneg hρ.le _))
  rw [Real.norm_eq_abs]
  exact abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le hhar ω s

/-- **The Laurent series in an annulus** [BDS82, 12.2.2, p. 90], `n + 1 ≥ 3`: for `f` monogenic of
class `C¹` near the closed annulus `R₁ ≤ |x| ≤ R₂`, `0 < R₁ < R₂`, there are homogeneous monogenic polynomials
`A_k`, `B_k` of degree `k` with
`f(x) = ∑ₖ A_k(x) + ∑ₖ x B_k(x)/|x|^{n+1+2k}` on `R₁ < |x| < R₂`, the first series the Cauchy integral over the
outer sphere, the second over the inner one. -/
theorem exists_hasSum_laurent_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    (hsub : euclideanClosedAnnulus 0 R₁ R₂ ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ ρ ∈ Ioo R₁ R₂, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
        ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k) ∧
      (∀ M, 0 ≤ M → (∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (R₂ • 𝔢 ω)‖ ≤ M) → ∀ k,
        ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ R₂⁻¹ ^ k * (‖sphereContinuousL2 (n + 1)‖ * M)) ∧
      (∀ M, 0 ≤ M → (∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (R₁ • 𝔢 ω)‖ ≤ M) → ∀ k,
        ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤
          R₁ ^ (n + k) * (‖sphereContinuousL2 (n + 1)‖ * M)) ∧
      ∀ x ∈ euclideanAnnulus 0 R₁ R₂, ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x := by
  have hR2 : 0 < R₂ := h1.trans h12
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hc : ∀ R, R = R₁ ∨ R = R₂ → Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates f (R • 𝔢 u) := fun R hR => by
    have hR0 : 0 ≤ R := by rcases hR with rfl | rfl <;> linarith
    refine hfc.comp_continuous (by fun_prop) fun u => hsub ?_
    show R₁ ≤ euclideanNorm (R • 𝔢 u - 0) ∧ euclideanNorm (R • 𝔢 u - 0) ≤ R₂
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hR0]
    rcases hR with rfl | rfl
    · exact ⟨le_rfl, h12.le⟩
    · exact ⟨h12.le, le_rfl⟩
  have hc₁ := hc R₁ (Or.inl rfl)
  have hc₂ := hc R₂ (Or.inr rfl)
  obtain ⟨M, hM, hMsum⟩ :=
    exists_hasSum_sphereIntegral_cauchyKernel_mul (n := n + 1) (by omega) (sphereDataL2 hc₂)
  obtain ⟨N, hN, hNsum⟩ :=
    exists_hasSum_sphereIntegral_cauchyKernel_mul_outer (n := n + 1) (by omega) (sphereDataL2 hc₁)
  refine ⟨fun k => (R₂⁻¹ ^ k) • M k, fun k => (-(R₁ ^ (n + k))) • N k,
    fun k => ⟨Submodule.smul_mem _ _ (hM k).1, Submodule.smul_mem _ _ (hN k).1⟩, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · -- normal convergence on the spheres
    intro ρ hρ
    have hρ0 : 0 < ρ := h1.trans hρ.1
    set c₂ := ‖sphereDataL2 hc₂‖
    set c₁ := ‖sphereDataL2 hc₁‖
    refine ⟨fun k => (ρ / R₂) ^ k * (sphericalHarmonicSupConst (n + 1) k * c₂) +
      (R₁ / ρ) ^ (n + k) * (sphericalHarmonicSupConst (n + 1) (k + 1) * c₁), ?_, fun k ω => ⟨?_, ?_⟩⟩
    · refine Summable.add ?_ ?_
      · simpa [mul_assoc] using (summable_pow_mul_sphericalHarmonicSupConst (n := n + 1) (by omega)
          (div_pos hρ0 hR2).le ((div_lt_one hR2).2 hρ.2)).mul_right c₂
      · have hs := (summable_nat_add_iff 1).2 (summable_pow_mul_sphericalHarmonicSupConst (n := n + 1)
          (by omega) (div_pos h1 hρ0).le ((div_lt_one hρ0).2 hρ.1))
        refine (hs.mul_left ((R₁ / ρ) ^ (n - 1) * c₁)).congr fun k => ?_
        rw [show n + k = (n - 1) + (k + 1) by omega, pow_add]
        ring
    · have hMk := Submodule.smul_mem _ (R₂⁻¹ ^ k) (hM k).1
      refine (norm_realize_smul_le hMk hρ0.le ω).trans ?_
      beta_reduce
      have h0 : 0 ≤ sphericalHarmonicSupConst (n + 1) k := Real.sqrt_nonneg _
      have h0' : 0 ≤ sphericalHarmonicSupConst (n + 1) (k + 1) := Real.sqrt_nonneg _
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (pow_nonneg (div_pos h1 hρ0).le _)
        (mul_nonneg h0' (norm_nonneg _)))
      rw [map_smul, norm_smul, (hM k).2, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 hR2.le) _),
        div_pow, div_eq_mul_inv, ← inv_pow]
      have hP : ‖sphericalMonogenicProjection (n + 1) k (sphereDataL2 hc₂)‖ ≤ c₂ :=
        Submodule.norm_starProjection_apply_le _ _
      have := mul_le_mul_of_nonneg_left hP (mul_nonneg (pow_nonneg hρ0.le k)
        (mul_nonneg (pow_nonneg (inv_nonneg.2 hR2.le) k) h0))
      nlinarith [this]
    · have hNk := Submodule.smul_mem _ (-(R₁ ^ (n + k))) (hN k).1
      refine (norm_outerTerm_le hNk hρ0 ω).trans ?_
      beta_reduce
      have h0 : 0 ≤ sphericalHarmonicSupConst (n + 1) k := Real.sqrt_nonneg _
      have h0' : 0 ≤ sphericalHarmonicSupConst (n + 1) (k + 1) := Real.sqrt_nonneg _
      refine le_add_of_nonneg_of_le (mul_nonneg (pow_nonneg (div_pos hρ0 hR2).le _)
        (mul_nonneg h0 (norm_nonneg _))) ?_
      have hpos : polynomialPosition ((-(R₁ ^ (n + k))) • N k) =
          (-(R₁ ^ (n + k))) • polynomialPosition (N k) :=
        map_smul polynomialPositionLinearMap _ _
      rw [hpos, map_smul, norm_smul, (hN k).2, norm_neg, norm_neg,
        Real.norm_of_nonneg (pow_nonneg h1.le _), div_pow, div_eq_mul_inv]
      have hQ : ‖sphericalMonogenicPositionProjection (n + 1) k (sphereDataL2 hc₁)‖ ≤ c₁ :=
        Submodule.norm_starProjection_apply_le _ _
      have := mul_le_mul_of_nonneg_left hQ (mul_nonneg (inv_nonneg.2 (pow_nonneg hρ0.le (n + k)))
        (mul_nonneg (pow_nonneg h1.le (n + k)) h0'))
      nlinarith [this]
  · -- the coefficients by the data on the outer sphere
    intro M hM0 hMb k
    have hP : ‖sphericalMonogenicProjection (n + 1) k (sphereDataL2 hc₂)‖ ≤ ‖sphereDataL2 hc₂‖ :=
      Submodule.norm_starProjection_apply_le _ _
    rw [map_smul, norm_smul, (hM k).2, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.2 hR2.le) _)]
    exact mul_le_mul_of_nonneg_left (hP.trans (norm_sphereDataL2_le hc₂ hM0 hMb))
      (pow_nonneg (inv_nonneg.2 hR2.le) _)
  · -- the coefficients by the data on the inner sphere
    intro M hM0 hMb k
    have hQ : ‖sphericalMonogenicPositionProjection (n + 1) k (sphereDataL2 hc₁)‖ ≤
        ‖sphereDataL2 hc₁‖ := Submodule.norm_starProjection_apply_le _ _
    have hpos : polynomialPosition ((-(R₁ ^ (n + k))) • N k) =
        (-(R₁ ^ (n + k))) • polynomialPosition (N k) :=
      map_smul polynomialPositionLinearMap _ _
    rw [hpos, map_smul, norm_smul, (hN k).2, norm_neg, norm_neg,
      Real.norm_of_nonneg (pow_nonneg h1.le _)]
    exact mul_le_mul_of_nonneg_left (hQ.trans (norm_sphereDataL2_le hc₁ hM0 hMb))
      (pow_nonneg h1.le _)
  -- `x = ρω`
  have hx' : R₁ < euclideanNorm x ∧ euclideanNorm x < R₂ := by
    simpa [euclideanAnnulus] using hx
  set ρ := euclideanNorm x with hρdef
  have hρ : 0 < ρ := h1.trans hx'.1
  obtain ⟨ω, hω⟩ := exists_eq_norm_smul_unitSphere (n := n + 1) (by omega) ((𝔢).symm x)
  rw [norm_euclideanSpaceEquiv_symm, ← hρdef] at hω
  have hxω : x = 𝔢 (ρ • (ω : EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← hω, ContinuousLinearEquiv.apply_symm_apply]
  have hxω' : x = ρ • 𝔢 ω := by rw [hxω, map_smul]
  refine ⟨ballFluxMul 0 R₂ (fun y => fundamentalSolution (n + 1) (y - x)) f,
    -ballFluxMul 0 R₁ (fun y => fundamentalSolution (n + 1) (y - x)) f, ?_, ?_, ?_⟩
  · -- the inner series
    have hr : |ρ / R₂| < 1 := by
      rw [abs_of_pos (div_pos hρ hR2), div_lt_one hR2]; exact hx'.2
    have h := hMsum ω hr
    rw [hxω, ballFluxMul_eq_sphereIntegral hR2 ρ ω hc₂]
    refine h.congr_fun fun k => ?_
    rw [map_smul, Pi.smul_apply, map_smul, show 𝔢 ((ρ / R₂) • (ω : EuclideanSpace ℝ (Fin (n + 1)))) =
      R₂⁻¹ • 𝔢 (ρ • (ω : EuclideanSpace ℝ (Fin (n + 1)))) by
        rw [map_smul, map_smul, smul_smul, div_eq_inv_mul],
      cliffordPolynomialRealize_smul_of_mem_homogeneous
        ((mem_homogeneousMonogenicSubmodule _).1 (hM k).1).1, map_smul, map_smul]
  · -- the outer series
    have hs0 : 0 < R₁ / ρ := div_pos h1 hρ
    have hs1 : R₁ / ρ < 1 := (div_lt_one hρ).2 hx'.1
    have h := (hNsum ω hs0 hs1).neg
    rw [inv_div] at h
    rw [hxω, ballFluxMul_eq_sphereIntegral h1 ρ ω hc₁]
    refine h.congr_fun fun k => ?_
    rw [← hxω, hxω']
    have hNk := ((mem_homogeneousMonogenicSubmodule _).1 (hN k).1).1
    simp only [map_smul, Pi.smul_apply,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hNk, sphereRestrict_apply, Nat.add_sub_cancel,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [← neg_smul]
    congr 1
    have hρ0 := hρ.ne'
    field_simp
    rw [div_pow, neg_inj]
    field_simp
    ring
  · rw [← sub_eq_add_neg]
    exact ballFluxMul_sub_ballFluxMul_fundamentalSolution_sub h1 hx hU hsub hf hD

/-! ## Uniqueness -/

/-- `(x B)|_S = 0` forces `B = 0` for `B` homogeneous: `ω (ω B(ω)) = −B(ω)`. -/
theorem eq_zero_of_sphereRestrict_polynomialPosition_eq_zero {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousCliffordSubmodule (n + 1) k)
    (h : sphereRestrict (n + 1) (polynomialPosition B) = 0) : B = 0 := by
  have h5 : sphereRestrict (n + 1) B = 0 := by
    funext ω
    have hω := congrFun h ω
    simp only [Pi.zero_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition,
      smoothPosition] at hω ⊢
    have hunit : ∑ k, 𝔢 (ω : EuclideanSpace ℝ (Fin (n + 1))) k ^ 2 = 1 := sum_sq_of_mem_unitSphere ω.2
    have := congrArg (fun c => ι (𝔢 ω) * c) hω
    simp only [mul_zero, ← mul_assoc, ι_mul_ι_self_of_unit hunit, neg_one_mul, neg_eq_zero] at this
    exact this
  exact sphereRestrict_injOn_homogeneous (by omega) hB (Submodule.zero_mem _)
    (h5.trans (map_zero _).symm)

/-- `|[ā b]₀| ≤ 2^{n+1} |a| |b|` in the sup norm of the coordinates. -/
theorem abs_cliffordScalarCoord_cliffordConj_mul_le (a b : EuclideanCliffordAlgebra (n + 1)) :
    |cliffordScalarCoord (n + 1) (cliffordConj a * b)| ≤
      (Fintype.card (Finset (Fin (n + 1))) : ℝ) * (‖𝔈 a‖ * ‖𝔈 b‖) := by
  rw [cliffordScalarCoord_cliffordConj_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ S, |(euclideanCliffordBasis (n + 1)).repr a S * (euclideanCliffordBasis (n + 1)).repr b S|
      ≤ ∑ _S : Finset (Fin (n + 1)), ‖𝔈 a‖ * ‖𝔈 b‖ := Finset.sum_le_sum fun S _ => by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm (𝔈 a) S) (norm_le_pi_norm (𝔈 b) S) (abs_nonneg _)
          (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem cliffordScalarCoord_cliffordConj_mul_eq_sum (a b : EuclideanCliffordAlgebra (n + 1)) :
    cliffordScalarCoord (n + 1) (cliffordConj a * b) = ∑ S, 𝔈 a S * 𝔈 b S :=
  cliffordScalarCoord_cliffordConj_mul a b

/-- **Termwise pairing**: a series of continuous functions on the sphere, dominated by a summable
sequence, may be paired termwise with a continuous function. -/
theorem hasSum_sphereScalarInner {T : ℕ → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {F G : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ∀ k, Continuous (sphereCoordinates (T k))) (hG : Continuous (sphereCoordinates G))
    {C : ℕ → ℝ} (hC : Summable C) (hb : ∀ k ω, ‖𝔈 (T k ω)‖ ≤ C k)
    (hs : ∀ ω, HasSum (fun k => 𝔈 (T k ω)) (𝔈 (F ω))) :
    HasSum (fun k => sphereScalarInner G (T k)) (sphereScalarInner G F) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  set c : ℝ := (Fintype.card (Finset (Fin (n + 1))) : ℝ)
  refine hasSum_integral_of_dominated_convergence (fun k _ => c * (K * C k)) (fun k => ?_)
    (fun k => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_) (integrable_const _)
    (Eventually.of_forall fun ω => ?_)
  · have : Continuous fun ω => ∑ S, 𝔈 (G ω) S * 𝔈 (T k ω) S :=
      continuous_finsetSum _ fun S _ => ((continuous_apply S).comp hG).mul ((continuous_apply S).comp (hT k))
    exact (this.congr fun ω => (cliffordScalarCoord_cliffordConj_mul_eq_sum _ _).symm).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_cliffordScalarCoord_cliffordConj_mul_le _ _).trans ?_
    have h1 := hK ω trivial
    have h2 := hb k ω
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) hc0
  · exact (hC.mul_left K).mul_left c
  · simp only [cliffordScalarCoord_cliffordConj_mul_eq_sum]
    exact hasSum_sum fun S _ => ((Pi.hasSum.1 (hs ω)) S).mul_left _

/-- **The Laurent coefficients vanish** if the series vanishes on a sphere where it converges normally:
for `A_k`, `B_k ∈ M_k` with `∑ₖ (A_k(ρω) + ρω B_k(ρω)/ρ^{n+1+2k}) = 0` for all `ω`, the terms dominated by a
summable sequence, `A_k = B_k = 0`: pair with `A_j|_S` and `(x B_j)|_S`, the spaces `M_k|_S` and
`(x M_k)|_S` being mutually orthogonal. -/
theorem laurent_coeff_eq_zero {A B : ℕ → CliffordPolynomial (n + 1)}
    (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) {ρ : ℝ} (hρ : 0 < ρ)
    {C : ℕ → ℝ} (hC : Summable C)
    (hbd : ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
      ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k)
    (hsum : ∀ ω : unitSphere (n + 1), HasSum (fun k =>
      𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω)) +
      𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))) 0) :
    ∀ k, A k = 0 ∧ B k = 0 := by
  have hAh : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hA k)).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1
  set a : ℕ → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun k =>
    sphereRestrict (n + 1) (A k)
  set b : ℕ → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun k =>
    sphereRestrict (n + 1) (polynomialPosition (B k))
  set T : ℕ → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun k =>
    ρ ^ k • a k + (ρ ^ (n + k))⁻¹ • b k
  have ha : ∀ k, Continuous (sphereCoordinates (a k)) := fun k =>
    continuous_sphereCoordinates_sphereRestrict _
  have hb' : ∀ k, Continuous (sphereCoordinates (b k)) := fun k =>
    continuous_sphereCoordinates_sphereRestrict _
  have hTe : ∀ k ω, 𝔈 (T k ω) = 𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω)) +
      𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω))) := fun k ω => by
    rw [realize_smul_eq_smul_sphereRestrict (hAh k), outerTerm_eq (hBh k) hρ, ← map_add]
    rfl
  have hTc : ∀ k, Continuous (sphereCoordinates (T k)) := fun k => by
    have : sphereCoordinates (T k) = fun ω => ρ ^ k • sphereCoordinates (a k) ω +
        (ρ ^ (n + k))⁻¹ • sphereCoordinates (b k) ω := by
      funext ω; simp [T, sphereCoordinates_apply]
    rw [this]
    exact ((ha k).const_smul (ρ ^ k)).add ((hb' k).const_smul ((ρ ^ (n + k))⁻¹))
  have hTb : ∀ k ω, ‖𝔈 (T k ω)‖ ≤ C k + C k := fun k ω => by
    rw [hTe]; exact (norm_add_le _ _).trans (add_le_add (hbd k ω).1 (hbd k ω).2)
  have hTs : ∀ ω, HasSum (fun k => 𝔈 (T k ω)) (𝔈 ((0 : unitSphere (n + 1) →
      EuclideanCliffordAlgebra (n + 1)) ω)) := fun ω => by
    simp only [hTe, Pi.zero_apply, map_zero]; exact hsum ω
  have hpair : ∀ G : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Continuous (sphereCoordinates G) → HasSum (fun k => ρ ^ k * sphereScalarInner G (a k) +
        (ρ ^ (n + k))⁻¹ * sphereScalarInner G (b k)) 0 := fun G hG => by
    have h := hasSum_sphereScalarInner hTc hG (hC.add hC) hTb hTs
    have h0 : sphereScalarInner G 0 = 0 := by simp [sphereScalarInner]
    rw [h0] at h
    refine h.congr_fun fun k => ?_
    have hsa : Continuous (sphereCoordinates (ρ ^ k • a k)) := by
      have : sphereCoordinates (ρ ^ k • a k) = ρ ^ k • sphereCoordinates (a k) := by
        funext ω; simp [sphereCoordinates_apply]
      rw [this]; exact (ha k).const_smul (ρ ^ k)
    have hsb : Continuous (sphereCoordinates ((ρ ^ (n + k))⁻¹ • b k)) := by
      have : sphereCoordinates ((ρ ^ (n + k))⁻¹ • b k) = (ρ ^ (n + k))⁻¹ • sphereCoordinates (b k) := by
        funext ω; simp [sphereCoordinates_apply]
      rw [this]; exact (hb' k).const_smul ((ρ ^ (n + k))⁻¹)
    rw [sphereScalarInner_add_right hG hsa hsb, sphereScalarInner_smul_right,
      sphereScalarInner_smul_right]
  intro j
  have hne : ∀ {x : ℝ}, x ≠ 0 → ∀ {y : ℝ}, x * y = 0 → y = 0 := fun hx _ h =>
    (mul_eq_zero.1 h).resolve_left hx
  constructor
  · -- pair with `A_j|_S`
    have h := hpair (a j) (ha j)
    have hsingle : HasSum (fun k => ρ ^ k * sphereScalarInner (a j) (a k) +
        (ρ ^ (n + k))⁻¹ * sphereScalarInner (a j) (b k))
        (ρ ^ j * sphereScalarInner (a j) (a j) + (ρ ^ (n + j))⁻¹ * sphereScalarInner (a j) (b j)) :=
      hasSum_single j fun k hk => by
        rw [show sphereScalarInner (a j) (a k) = 0 from
          sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne (hA j) (hA k) (Ne.symm hk),
          show sphereScalarInner (a j) (b k) = 0 from
          sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero (hA j) (hB k)]
        ring
    have hb0 : sphereScalarInner (a j) (b j) = 0 :=
      sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero (hA j) (hB j)
    have h2 := h.unique hsingle
    rw [hb0, mul_zero, add_zero] at h2
    have h3 := hne (pow_ne_zero j hρ.ne') h2.symm
    have h4 := (sphereScalarInner_self_eq_zero_iff (ha j)).1 h3
    exact sphereRestrict_injOn_homogeneous (by omega) (hAh j) (Submodule.zero_mem _)
      (h4.trans (map_zero _).symm)
  · -- pair with `(x B_j)|_S`
    have h := hpair (b j) (hb' j)
    have hsingle : HasSum (fun k => ρ ^ k * sphereScalarInner (b j) (a k) +
        (ρ ^ (n + k))⁻¹ * sphereScalarInner (b j) (b k))
        (ρ ^ j * sphereScalarInner (b j) (a j) + (ρ ^ (n + j))⁻¹ * sphereScalarInner (b j) (b j)) :=
      hasSum_single j fun k hk => by
        rw [sphereScalarInner_comm (b j) (a k), show sphereScalarInner (a k) (b j) = 0 from
          sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero (hA k) (hB j),
          show sphereScalarInner (b j) (b k) = 0 from
          sphereScalarInner_sphereRestrict_eq_zero_of_sphereInner_eq_zero
            (sphereInner_polynomialPositionPower_eq_zero_of_ne (hB j) (hB k) (Ne.symm hk) 1 1)]
        ring
    have ha0 : sphereScalarInner (b j) (a j) = 0 := by
      rw [sphereScalarInner_comm]
      exact sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero (hA j) (hB j)
    have h2 := h.unique hsingle
    rw [ha0, mul_zero, zero_add] at h2
    have h3 := hne (inv_ne_zero (pow_ne_zero (n + j) hρ.ne')) h2.symm
    have h4 := (sphereScalarInner_self_eq_zero_iff (hb' j)).1 h3
    exact eq_zero_of_sphereRestrict_polynomialPosition_eq_zero (hBh j) h4

/-- The terms of the Laurent series at `ρω`. -/
def laurentTerm (A B : CliffordPolynomial (n + 1)) (k : ℕ) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  𝔈 (cliffordPolynomialRealize (n + 1) A x) +
    𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) B x))

theorem laurentTerm_sub (A B A' B' : CliffordPolynomial (n + 1)) (k : ℕ) (x : EuclideanPoint (n + 1)) :
    laurentTerm (A - A') (B - B') k x = laurentTerm A B k x - laurentTerm A' B' k x := by
  simp only [laurentTerm, map_sub, Pi.sub_apply, mul_sub, smul_sub]
  abel

/-- **Uniqueness of the Laurent coefficients** [BDS82, 12.2.2]: two Laurent series converging normally
to the same function on a sphere `|x| = ρ` have the same coefficients. -/
theorem laurent_coeff_unique {A B A' B' : ℕ → CliffordPolynomial (n + 1)}
    (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hA' : ∀ k, A' k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hB' : ∀ k, B' k ∈ homogeneousMonogenicSubmodule (n + 1) k) {ρ : ℝ} (hρ : 0 < ρ)
    {C C' : ℕ → ℝ} (hC : Summable C) (hC' : Summable C')
    (hbd : ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
      ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k)
    (hbd' : ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A' k) (ρ • 𝔢 ω))‖ ≤ C' k ∧
      ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B' k) (ρ • 𝔢 ω)))‖ ≤ C' k)
    {F : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hsum : ∀ ω : unitSphere (n + 1), HasSum (fun k => laurentTerm (A k) (B k) k (ρ • 𝔢 ω)) (F ω))
    (hsum' : ∀ ω : unitSphere (n + 1), HasSum (fun k => laurentTerm (A' k) (B' k) k (ρ • 𝔢 ω)) (F ω)) :
    ∀ k, A k = A' k ∧ B k = B' k := by
  have h := laurent_coeff_eq_zero (A := fun k => A k - A' k) (B := fun k => B k - B' k)
    (fun k => Submodule.sub_mem _ (hA k) (hA' k)) (fun k => Submodule.sub_mem _ (hB k) (hB' k)) hρ
    (hC.add hC') (fun k ω => ?_) (fun ω => ?_)
  · exact fun k => ⟨sub_eq_zero.1 (h k).1, sub_eq_zero.1 (h k).2⟩
  · simp only [map_sub, Pi.sub_apply, mul_sub, smul_sub]
    exact ⟨(norm_sub_le _ _).trans (add_le_add (hbd k ω).1 (hbd' k ω).1),
      (norm_sub_le _ _).trans (add_le_add (hbd k ω).2 (hbd' k ω).2)⟩
  · have := (hsum ω).sub (hsum' ω)
    rw [sub_self] at this
    refine this.congr_fun fun k => ?_
    rw [← laurentTerm_sub]
    rfl

/-- **The Laurent series on a union of annuli**: for closed annuli `r₁ m ≤ |x| ≤ r₂ m` in an open `Ω` on which
`f` is monogenic, all containing the sphere `|x| = ρ₀` inside, one family of coefficients serves every open
annulus `r₁ m < |x| < r₂ m`. -/
theorem exists_hasSum_laurent_iUnion (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 1 f Ω) (hD : EqOn (smoothDirac f) 0 Ω)
    {r₁ r₂ : ℕ → ℝ} (hr₁ : ∀ m, 0 < r₁ m) {ρ₀ : ℝ} (hρ₀ : ∀ m, ρ₀ ∈ Ioo (r₁ m) (r₂ m))
    (hsub : ∀ m, euclideanClosedAnnulus 0 (r₁ m) (r₂ m) ⊆ Ω) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ m, ∀ ρ ∈ Ioo (r₁ m) (r₂ m), ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
        ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k) ∧
      ∀ m, ∀ x ∈ euclideanAnnulus 0 (r₁ m) (r₂ m), ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x := by
  have hr₁₂ : ∀ m, r₁ m < r₂ m := fun m => (hρ₀ m).1.trans (hρ₀ m).2
  have hex := fun m => exists_hasSum_laurent_annulus hn hΩ (hr₁ m) (hr₁₂ m) (hsub m) hf hD
  choose A B hAB hC _ _ hsum using hex
  have hρ₀0 : 0 < ρ₀ := (hr₁ 0).trans (hρ₀ 0).1
  have hinside : ∀ m (ω : unitSphere (n + 1)),
      ρ₀ • 𝔢 ω ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) (r₁ m) (r₂ m) := fun m ω => by
    show r₁ m < euclideanNorm (ρ₀ • 𝔢 ω - 0) ∧ euclideanNorm (ρ₀ • 𝔢 ω - 0) < r₂ m
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ₀0.le]
    exact hρ₀ m
  have hcomb : ∀ m (ω : unitSphere (n + 1)), HasSum (fun k => laurentTerm (A m k) (B m k) k (ρ₀ • 𝔢 ω))
      (cliffordCoordinates f (ρ₀ • 𝔢 ω)) := fun m ω => by
    obtain ⟨a, b, ha, hb, hab⟩ := hsum m _ (hinside m ω)
    rw [← hab]
    exact ha.add hb
  have hsame : ∀ m k, A m k = A 0 k ∧ B m k = B 0 k := fun m => by
    obtain ⟨C, hCs, hCb⟩ := hC m ρ₀ (hρ₀ m)
    obtain ⟨C', hCs', hCb'⟩ := hC 0 ρ₀ (hρ₀ 0)
    exact laurent_coeff_unique (fun k => (hAB m k).1) (fun k => (hAB m k).2) (fun k => (hAB 0 k).1)
      (fun k => (hAB 0 k).2) hρ₀0 hCs hCs' hCb hCb' (hcomb m) (hcomb 0)
  refine ⟨A 0, B 0, hAB 0, fun m ρ hρ => ?_, fun m x hx => ?_⟩
  · obtain ⟨C, hCs, hCb⟩ := hC m ρ hρ
    exact ⟨C, hCs, fun k ω => by rw [← (hsame m k).1, ← (hsame m k).2]; exact hCb k ω⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hsum m x hx
    refine ⟨a, b, ?_, ?_, hab⟩
    · exact ha.congr_fun fun k => by rw [(hsame m k).1]
    · exact hb.congr_fun fun k => by rw [(hsame m k).2]

/-- Every radius in `(a, b)` lies in `(a + δ/(m + 3), b − δ/(m + 3))`, `δ = b − a`, for `m` large. -/
theorem exists_mem_Ioo_shrink {a b ρ : ℝ} (hρ : ρ ∈ Ioo a b) :
    ∃ m : ℕ, ρ ∈ Ioo (a + (b - a) / (m + 3)) (b - (b - a) / (m + 3)) := by
  set ε := min (ρ - a) (b - ρ)
  have hε : 0 < ε := lt_min (by linarith [hρ.1]) (by linarith [hρ.2])
  have hδ : 0 < b - a := by linarith [hρ.1, hρ.2]
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / ε)
  have hlt : (b - a) / (m + 3) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith
  have e1 := min_le_left (ρ - a) (b - ρ)
  have e2 := min_le_right (ρ - a) (b - ρ)
  exact ⟨m, by constructor <;> linarith⟩

/-- **The Laurent series on the open annulus** [BDS82, 12.2.2, p. 90], `n + 1 ≥ 3`: for `f` monogenic of
class `C¹` on `R₁ < |x| < R₂`, there are unique (`laurent_coeff_unique`) homogeneous monogenic `A_k`, `B_k`
of degree `k` with `f(x) = ∑ₖ A_k(x) + ∑ₖ x B_k(x)/|x|^{n+1+2k}` on the whole annulus, both series converging
normally on every sphere `|x| = ρ` inside it. -/
theorem exists_hasSum_laurent_open_annulus (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R₁ R₂ : ℝ} (h1 : 0 < R₁)
    (h12 : R₁ < R₂) (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 R₁ R₂))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 R₁ R₂)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ ρ ∈ Ioo R₁ R₂, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
        ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k) ∧
      ∀ x ∈ euclideanAnnulus 0 R₁ R₂, ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x := by
  set δ := R₂ - R₁
  have hδ : 0 < δ := sub_pos.2 h12
  set r₁ : ℕ → ℝ := fun m => R₁ + δ / (m + 3)
  set r₂ : ℕ → ℝ := fun m => R₂ - δ / (m + 3)
  have hq : ∀ m : ℕ, 0 < δ / (m + 3) ∧ δ / (m + 3) < δ / 2 := fun m =>
    ⟨div_pos hδ (by positivity), div_lt_div_of_pos_left hδ (by norm_num) (by linarith [
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  have hr₁ : ∀ m, 0 < r₁ m := by
    intro m; have := (hq m).1; simp only [r₁]; linarith
  have hρ₀ : ∀ m, (R₁ + R₂) / 2 ∈ Ioo (r₁ m) (r₂ m) := by
    intro m; have := (hq m).2; simp only [r₁, r₂, δ, mem_Ioo] at this ⊢; constructor <;> linarith
  have hsubm : ∀ m, euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) (r₁ m) (r₂ m) ⊆
      euclideanAnnulus 0 R₁ R₂ := by
    intro m x hx
    have e1 : r₁ m ≤ euclideanNorm (x - 0) := hx.1
    have e2 : euclideanNorm (x - 0) ≤ r₂ m := hx.2
    simp only [r₁, r₂] at e1 e2
    show R₁ < euclideanNorm (x - 0) ∧ euclideanNorm (x - 0) < R₂
    constructor <;> linarith [(hq m).1]
  obtain ⟨A, B, hAB, hC, hsum⟩ := exists_hasSum_laurent_iUnion hn (isOpen_euclideanAnnulus 0 R₁ R₂)
    hf hD hr₁ hρ₀ hsubm
  have hexm : ∀ ρ ∈ Ioo R₁ R₂, ∃ m, ρ ∈ Ioo (r₁ m) (r₂ m) := fun ρ hρ => exists_mem_Ioo_shrink hρ
  refine ⟨A, B, hAB, fun ρ hρ => ?_, fun x hx => ?_⟩
  · obtain ⟨m, hm⟩ := hexm ρ hρ
    exact hC m ρ hm
  · obtain ⟨m, hm⟩ := hexm (euclideanNorm (x - 0)) hx
    exact hsum m x hm

/-- **The Laurent series about an isolated singular point** [BDS82, 12.3.2, p. 94], `n + 1 ≥ 3`: for `f`
monogenic of class `C¹` on the punctured ball `0 < |x| < R`, `f(x) = ∑ₖ A_k(x) + ∑ₖ x B_k(x)/|x|^{n+1+2k}` there,
`A_k`, `B_k` homogeneous monogenic of degree `k`, normally convergent on every sphere inside. -/
theorem exists_hasSum_laurent_punctured_ball (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 0 R)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ ρ ∈ Ioo 0 R, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
        ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k) ∧
      ∀ x ∈ euclideanAnnulus 0 0 R, ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x := by
  have hq : ∀ m : ℕ, 0 < R / (m + 3) ∧ R / (m + 3) < R / 2 := fun m =>
    ⟨div_pos hR (by positivity), div_lt_div_of_pos_left hR (by norm_num) (by linarith [
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])⟩
  set r₁ : ℕ → ℝ := fun m => 0 + (R - 0) / (m + 3)
  set r₂ : ℕ → ℝ := fun m => R - (R - 0) / (m + 3)
  have hr₁ : ∀ m, 0 < r₁ m := by intro m; have := (hq m).1; simp only [r₁, sub_zero]; linarith
  have hρ₀ : ∀ m, R / 2 ∈ Ioo (r₁ m) (r₂ m) := by
    intro m; have := (hq m).2; simp only [r₁, r₂, sub_zero, mem_Ioo]; constructor <;> linarith
  have hsubm : ∀ m, euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) (r₁ m) (r₂ m) ⊆
      euclideanAnnulus 0 0 R := by
    intro m x hx
    have e1 : r₁ m ≤ euclideanNorm (x - 0) := hx.1
    have e2 : euclideanNorm (x - 0) ≤ r₂ m := hx.2
    simp only [r₁, r₂, sub_zero] at e1 e2
    show 0 < euclideanNorm (x - 0) ∧ euclideanNorm (x - 0) < R
    rw [sub_zero]
    constructor <;> linarith [(hq m).1]
  obtain ⟨A, B, hAB, hC, hsum⟩ := exists_hasSum_laurent_iUnion hn (isOpen_euclideanAnnulus 0 0 R)
    hf hD hr₁ hρ₀ hsubm
  refine ⟨A, B, hAB, fun ρ hρ => ?_, fun x hx => ?_⟩
  · obtain ⟨m, hm⟩ := exists_mem_Ioo_shrink hρ
    exact hC m ρ hm
  · obtain ⟨m, hm⟩ := exists_mem_Ioo_shrink (show euclideanNorm (x - 0) ∈ Ioo 0 R from hx)
    exact hsum m x hm

/-- **The Laurent series about an isolated singular point `a`** [BDS82, 12.3.2, p. 94], `n + 1 ≥ 3`: for `f`
monogenic of class `C¹` on `0 < |x − a| < R`, `f(x) = ∑ₖ A_k(x − a) + ∑ₖ (x − a) B_k(x − a)/|x − a|^{n+1+2k}` there. -/
theorem exists_hasSum_laurent_punctured_ball_center (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (a : EuclideanPoint (n + 1)) {R : ℝ}
    (hR : 0 < R) (hf : CliffordContDiffOn 1 f (euclideanAnnulus a 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus a 0 R)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∀ x ∈ euclideanAnnulus a 0 R, ∃ α β,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) (x - a))) α ∧
        HasSum (fun k => 𝔈 ((euclideanNorm (x - a) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (x - a) * cliffordPolynomialRealize (n + 1) (B k) (x - a)))) β ∧
        α + β = cliffordCoordinates f x := by
  have hmaps : MapsTo (fun y : EuclideanPoint (n + 1) => y + a) (euclideanAnnulus 0 0 R)
      (euclideanAnnulus a 0 R) := fun y hy => by
    show 0 < euclideanNorm (y + a - a) ∧ euclideanNorm (y + a - a) < R
    rw [add_sub_cancel_right]
    simpa [euclideanAnnulus] using hy
  have hg : CliffordContDiffOn 1 (fun y => f (y + a)) (euclideanAnnulus 0 0 R) := by
    unfold CliffordContDiffOn
    have : cliffordCoordinates (fun y => f (y + a)) = cliffordCoordinates f ∘ fun y => y + a := rfl
    rw [this]
    exact (show ContDiffOn ℝ 1 (cliffordCoordinates f) (euclideanAnnulus a 0 R) from hf).comp
      (contDiff_id.add contDiff_const).contDiffOn hmaps
  have hDg : EqOn (smoothDirac fun y => f (y + a)) 0 (euclideanAnnulus 0 0 R) := fun y hy => by
    rw [smoothDirac_comp_add]; exact hD (hmaps hy)
  obtain ⟨A, B, hAB, -, hsum⟩ := exists_hasSum_laurent_punctured_ball hn hR hg hDg
  refine ⟨A, B, hAB, fun x hx => ?_⟩
  have hx' : x - a ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R := by
    show 0 < euclideanNorm (x - a - 0) ∧ euclideanNorm (x - a - 0) < R
    rw [sub_zero]; exact hx
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hsum _ hx'
  refine ⟨α, β, hα, hβ, ?_⟩
  rw [hαβ, cliffordCoordinates_apply, cliffordCoordinates_apply, sub_add_cancel]

/-- **The Laurent series on `ℝ^{n+1} ∖ {0}`**, `n + 1 ≥ 3`: for `f` monogenic of class `C¹` off the origin,
`f(x) = ∑ₖ A_k(x) + ∑ₖ x B_k(x)/|x|^{n+1+2k}` for every `x ≠ 0`, normally convergent on every sphere. -/
theorem exists_hasSum_laurent_punctured (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x}) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ ρ : ℝ, 0 < ρ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
        ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k) ∧
      ∀ x, 0 < euclideanNorm x → ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x := by
  have hΩ : IsOpen {x : EuclideanPoint (n + 1) | 0 < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  set r₁ : ℕ → ℝ := fun m => ((m : ℝ) + 2)⁻¹
  set r₂ : ℕ → ℝ := fun m => (m : ℝ) + 2
  have hm2 : ∀ m : ℕ, (1 : ℝ) < (m : ℝ) + 2 := fun m => by
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hr₁ : ∀ m, 0 < r₁ m := fun m => inv_pos.2 (by linarith [hm2 m])
  have hρ₀ : ∀ m, (1 : ℝ) ∈ Ioo (r₁ m) (r₂ m) := fun m =>
    ⟨inv_lt_one_of_one_lt₀ (hm2 m), hm2 m⟩
  have hsubm : ∀ m, euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) (r₁ m) (r₂ m) ⊆
      {x | 0 < euclideanNorm x} := by
    intro m x hx
    have e1 : r₁ m ≤ euclideanNorm (x - 0) := hx.1
    rw [sub_zero] at e1
    exact (hr₁ m).trans_le e1
  obtain ⟨A, B, hAB, hC, hsum⟩ := exists_hasSum_laurent_iUnion hn hΩ hf hD hr₁ hρ₀ hsubm
  have hexm : ∀ ρ : ℝ, 0 < ρ → ∃ m, ρ ∈ Ioo (r₁ m) (r₂ m) := by
    intro ρ hρ
    obtain ⟨m, hm⟩ := exists_nat_gt (max ρ ρ⁻¹)
    refine ⟨m, ?_, ?_⟩
    · show ((m : ℝ) + 2)⁻¹ < ρ
      rw [inv_lt_comm₀ (by linarith [hm2 m]) hρ]
      linarith [le_max_right ρ ρ⁻¹]
    · show ρ < (m : ℝ) + 2
      linarith [le_max_left ρ ρ⁻¹]
  refine ⟨A, B, hAB, fun ρ hρ => ?_, fun x hx => ?_⟩
  · obtain ⟨m, hm⟩ := hexm ρ hρ
    exact hC m ρ hm
  · obtain ⟨m, hm⟩ := hexm _ hx
    exact hsum m x (show r₁ m < euclideanNorm (x - 0) ∧ euclideanNorm (x - 0) < r₂ m by
      rw [sub_zero]; exact hm)

/-- **The Laurent coefficients are bounded by the data** [BDS82, 12.2.2, (12.6)]: if `A`, `B` expand `f` normally on
the middle sphere of a closed annulus `R₁ ≤ |x| ≤ R₂` in the open set `Ω` where `f` is monogenic, then
`‖A_k|_S‖ ≤ R₂^{−k} K M₂` and `‖(x B_k)|_S‖ ≤ R₁^{n+k} K M₁` for bounds `M₁`, `M₂` of `f` on the two spheres,
`K = ‖sphereContinuousL2‖`. -/
theorem laurent_coeff_norm_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 1 f Ω) (hD : EqOn (smoothDirac f) 0 Ω)
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) (hsub : euclideanClosedAnnulus 0 R₁ R₂ ⊆ Ω)
    {C : ℕ → ℝ} (hCs : Summable C)
    (hCb : ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (((R₁ + R₂) / 2) • 𝔢 ω))‖ ≤ C k ∧
      ‖𝔈 ((euclideanNorm (((R₁ + R₂) / 2) • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (((R₁ + R₂) / 2) • 𝔢 ω) *
          cliffordPolynomialRealize (n + 1) (B k) (((R₁ + R₂) / 2) • 𝔢 ω)))‖ ≤ C k)
    (hsum : ∀ ω : unitSphere (n + 1), HasSum (fun k => laurentTerm (A k) (B k) k (((R₁ + R₂) / 2) • 𝔢 ω))
      (cliffordCoordinates f (((R₁ + R₂) / 2) • 𝔢 ω)))
    {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (R₁ • 𝔢 ω)‖ ≤ M₁)
    (hM₂ : ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (R₂ • 𝔢 ω)‖ ≤ M₂) (k : ℕ) :
    ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ R₂⁻¹ ^ k * (‖sphereContinuousL2 (n + 1)‖ * M₂) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤
        R₁ ^ (n + k) * (‖sphereContinuousL2 (n + 1)‖ * M₁) := by
  obtain ⟨A', B', hAB', hC', hA'b, hB'b, hsum'⟩ :=
    exists_hasSum_laurent_annulus hn hΩ h1 h12 hsub hf hD
  set ρ := (R₁ + R₂) / 2
  have hρ : ρ ∈ Ioo R₁ R₂ := ⟨by simp only [ρ]; linarith, by simp only [ρ]; linarith⟩
  have hρ0 : 0 < ρ := h1.trans hρ.1
  obtain ⟨Cρ, hCρs, hCρ⟩ := hC' ρ hρ
  have hmem : ∀ ω : unitSphere (n + 1), ρ • 𝔢 ω ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) R₁ R₂ :=
    fun ω => by
      show R₁ < euclideanNorm (ρ • 𝔢 ω - 0) ∧ euclideanNorm (ρ • 𝔢 ω - 0) < R₂
      rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ0.le]
      exact hρ
  have hsame := laurent_coeff_unique (fun k => (hAB' k).1) (fun k => (hAB' k).2)
    (fun k => (hAB k).1) (fun k => (hAB k).2) hρ0 hCρs hCs hCρ hCb
    (F := fun ω => cliffordCoordinates f (ρ • 𝔢 ω))
    (fun ω => by
      obtain ⟨a, b, ha, hb, hab⟩ := hsum' _ (hmem ω)
      rw [← hab]; exact ha.add hb) hsum
  rw [← (hsame k).1, ← (hsame k).2]
  exact ⟨hA'b M₂ hM₂0 hM₂ k, hB'b M₁ hM₁0 hM₁ k⟩

/-- **Finite Laurent series under a growth bound** [BDS82, 12.3.10, p. 98], `n + 1 ≥ 3`: if `f` is monogenic on
`ℝ^{n+1} ∖ {0}` with `|f(x)| ≤ C (1 + |x|^l + |x|^{−(n+s)})`, then its Laurent series breaks off,
`f(x) = ∑_{k ≤ l} A_k(x) + ∑_{k ≤ s} x B_k(x)/|x|^{n+1+2k}` for `x ≠ 0`: the coefficients are bounded by the
data on any sphere, `|A_k|_S| ≤ R^{−k} K sup_{|y|=R} |f|`, `|(x B_k)|_S| ≤ R^{n+k} K sup_{|y|=R} |f|`, and
`R → ∞`, resp. `R → 0`. -/
theorem exists_laurent_finite_of_growth (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x}) {C : ℝ} (hC0 : 0 ≤ C) {l s : ℕ}
    (hgrowth : ∀ x, 0 < euclideanNorm x → ‖cliffordCoordinates f x‖ ≤
      C * (1 + euclideanNorm x ^ l + (euclideanNorm x ^ (n + s))⁻¹)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧ (∀ k, l < k → A k = 0) ∧
      (∀ k, s < k → B k = 0) ∧ ∀ x, 0 < euclideanNorm x → cliffordCoordinates f x =
        ∑ k ∈ Finset.range (l + 1), 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x) +
        ∑ k ∈ Finset.range (s + 1), 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x)) := by
  obtain ⟨A, B, hAB, hCb, hsum⟩ := exists_hasSum_laurent_punctured hn hf hD
  have hΩ : IsOpen {x : EuclideanPoint (n + 1) | 0 < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  set K := ‖sphereContinuousL2 (n + 1)‖
  set Mf : ℝ → ℝ := fun R => C * (1 + R ^ l + (R ^ (n + s))⁻¹)
  have hMf0 : ∀ R, 0 < R → 0 ≤ Mf R := fun R hR => mul_nonneg hC0 (by positivity)
  have hsph : ∀ R, 0 < R → ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (R • 𝔢 ω)‖ ≤ Mf R :=
    fun R hR ω => by
      have hn' : euclideanNorm (R • 𝔢 ω) = R := euclideanNorm_smul_euclideanSpaceEquiv hR.le ω
      have := hgrowth (R • 𝔢 ω) (by rw [hn']; exact hR)
      rwa [hn'] at this
  -- the coefficients are those of any annulus, with its bounds
  have hbounds : ∀ R₁ R₂, 0 < R₁ → R₁ < R₂ → ∀ k,
      ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ R₂⁻¹ ^ k * (K * Mf R₂) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ R₁ ^ (n + k) * (K * Mf R₁) := by
    intro R₁ R₂ h1 h12 k
    have hR2 : 0 < R₂ := h1.trans h12
    have hsub : euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) R₁ R₂ ⊆ {x | 0 < euclideanNorm x} :=
      fun x hx => by
        have e1 : R₁ ≤ euclideanNorm (x - 0) := hx.1
        rw [sub_zero] at e1
        exact h1.trans_le e1
    have hρ0 : 0 < (R₁ + R₂) / 2 := by linarith
    obtain ⟨Cρ, hCρs, hCρ⟩ := hCb _ hρ0
    exact laurent_coeff_norm_le hn hΩ hf hD hAB h1 h12 hsub hCρs hCρ
      (fun ω => by
        have hpos : 0 < euclideanNorm (((R₁ + R₂) / 2) • 𝔢 ω) := by
          rw [euclideanNorm_smul_euclideanSpaceEquiv hρ0.le]; exact hρ0
        obtain ⟨a, b, ha, hb, hab⟩ := hsum _ hpos
        rw [← hab]; exact ha.add hb)
      (hMf0 R₁ h1) (hMf0 R₂ hR2) (hsph R₁ h1) (hsph R₂ hR2) k
  have hK0 : 0 ≤ K := norm_nonneg (sphereContinuousL2 (n + 1))
  -- the inner coefficients of degree `k > l` vanish: `R → ∞`
  have hA0 : ∀ k, l < k → A k = 0 := by
    intro k hk
    have hle : ∀ R, 1 < R → ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ 3 * K * C * R⁻¹ ^ (k - l) := by
      intro R hR
      have hR0 : 0 < R := one_pos.trans hR
      refine ((hbounds 1 R one_pos hR k).1).trans ?_
      have h1 : (1 : ℝ) ≤ R ^ l := one_le_pow₀ hR.le
      have h2 : (R ^ (n + s))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR.le)
      have h3 : Mf R ≤ C * (3 * R ^ l) := mul_le_mul_of_nonneg_left (by linarith) hC0
      have h4 : R⁻¹ ^ k * R ^ l = R⁻¹ ^ (k - l) := by
        rw [show k = (k - l) + l by omega, pow_add, inv_pow R l, mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero l hR0.ne'), mul_one, Nat.add_sub_cancel]
      calc R⁻¹ ^ k * (K * Mf R) ≤ R⁻¹ ^ k * (K * (C * (3 * R ^ l))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK0)
              (pow_nonneg (inv_nonneg.2 hR0.le) _)
        _ = 3 * K * C * (R⁻¹ ^ k * R ^ l) := by ring
        _ = 3 * K * C * R⁻¹ ^ (k - l) := by rw [h4]
    have hlim : Tendsto (fun R : ℝ => 3 * K * C * R⁻¹ ^ (k - l)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.pow (k - l)).const_mul (3 * K * C)
      rwa [zero_pow (by omega), mul_zero] at this
    have h0 : ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ 0 :=
      ge_of_tendsto hlim ((eventually_gt_atTop 1).mono fun R hR => hle R hR)
    have hz := norm_le_zero_iff.1 h0
    exact sphereRestrict_injOn_homogeneous (by omega) ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
      (Submodule.zero_mem _) ((sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero hz).trans (map_zero _).symm)
  -- the outer coefficients of degree `k > s` vanish: `R → 0`
  have hB0 : ∀ k, s < k → B k = 0 := by
    intro k hk
    have hle : ∀ R, 0 < R → R < 1 →
        ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ 3 * K * C * R ^ (k - s) := by
      intro R hR0 hR1
      refine ((hbounds R 1 hR0 hR1 k).2).trans ?_
      have hpow1 : R ^ (n + s) ≤ 1 := pow_le_one₀ hR0.le hR1.le
      have h1 : (1 : ℝ) ≤ (R ^ (n + s))⁻¹ := one_le_inv₀ (pow_pos hR0 _) |>.2 hpow1
      have h2 : R ^ l ≤ 1 := pow_le_one₀ hR0.le hR1.le
      have h3 : Mf R ≤ C * (3 * (R ^ (n + s))⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hC0
      have h4 : R ^ (n + k) * (R ^ (n + s))⁻¹ = R ^ (k - s) := by
        rw [show n + k = (n + s) + (k - s) by omega, pow_add, mul_comm (R ^ (n + s)), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hR0.ne'), mul_one]
      calc R ^ (n + k) * (K * Mf R) ≤ R ^ (n + k) * (K * (C * (3 * (R ^ (n + s))⁻¹))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK0) (pow_nonneg hR0.le _)
        _ = 3 * K * C * (R ^ (n + k) * (R ^ (n + s))⁻¹) := by ring
        _ = 3 * K * C * R ^ (k - s) := by rw [h4]
    have hlim : Tendsto (fun R : ℝ => 3 * K * C * R ^ (k - s)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_pow (k - s)).tendsto (0 : ℝ)).const_mul (3 * K * C)
      rw [zero_pow (by omega), mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ),
        ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ 3 * K * C * R ^ (k - s) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with R hR
      exact hle R hR.1 hR.2
    have h0 := ge_of_tendsto hlim hev
    have hz := norm_le_zero_iff.1 h0
    exact eq_zero_of_sphereRestrict_polynomialPosition_eq_zero
      ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
      (sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero hz)
  refine ⟨A, B, hAB, hA0, hB0, fun x hx => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
  rw [← hab, ha.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range (l + 1)) ?_),
    hb.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range (s + 1)) ?_)]
  · intro k hk
    rw [hB0 k (by simp at hk; omega)]; simp
  · intro k hk
    rw [hA0 k (by simp at hk; omega)]; simp

/-- **Poles** [BDS82, 12.3.2, p. 94]: if `|f(x)| ≤ C |x|^{−e}` on the punctured ball `0 < |x| < R`, the second
Laurent series of `f` about `0` breaks off, `B_k = 0` for `n + k > e`: with `e = n + s` the singular point is a
pole of order `s + 1` in the source's indexing (`B_k = 0` for `k ≥ s + 1`); with `e = 0`, `f`
bounded, there is no singular part, as in the removability
criterion [BDS82, 12.3.9, p. 98]. -/
theorem laurent_outer_eq_zero_of_norm_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 0 R)) {C : ℝ} (hC0 : 0 ≤ C) {e : ℕ}
    (hbd : ∀ x ∈ euclideanAnnulus 0 0 R, ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm x ^ e)⁻¹) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ ρ ∈ Ioo 0 R, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖ ≤ C k ∧
        ‖𝔈 ((euclideanNorm (ρ • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (ρ • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (ρ • 𝔢 ω)))‖ ≤ C k) ∧
      (∀ k, e < n + k → B k = 0) ∧
      ∀ x ∈ euclideanAnnulus 0 0 R, ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x := by
  obtain ⟨A, B, hAB, hCb, hsum⟩ := exists_hasSum_laurent_punctured_ball hn hR hf hD
  refine ⟨A, B, hAB, hCb, fun k hk => ?_, hsum⟩
  set K := ‖sphereContinuousL2 (n + 1)‖
  have hK0 : 0 ≤ K := norm_nonneg (sphereContinuousL2 (n + 1))
  have hsph : ∀ r, 0 < r → r < R → ∀ ω : unitSphere (n + 1),
      ‖cliffordCoordinates f (r • 𝔢 ω)‖ ≤ C * (r ^ e)⁻¹ := fun r hr hrR ω => by
    have hn' : euclideanNorm (r • 𝔢 ω) = r := euclideanNorm_smul_euclideanSpaceEquiv hr.le ω
    have := hbd (r • 𝔢 ω) (show 0 < euclideanNorm (r • 𝔢 ω - 0) ∧ euclideanNorm (r • 𝔢 ω - 0) < R by
      rw [sub_zero, hn']; exact ⟨hr, hrR⟩)
    rwa [hn'] at this
  have hle : ∀ r, 0 < r → r < R / 2 →
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * C * r ^ (n + k - e) := by
    intro r hr hr2
    have hR2 : 0 < R / 2 := by linarith
    have hsub : euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) r (R / 2) ⊆ euclideanAnnulus 0 0 R :=
      fun x hx => by
        have e1 : r ≤ euclideanNorm (x - 0) := hx.1
        have e2 : euclideanNorm (x - 0) ≤ R / 2 := hx.2
        exact ⟨hr.trans_le e1, by linarith⟩
    have hρ0 : 0 < (r + R / 2) / 2 := by linarith
    have hρR : (r + R / 2) / 2 < R := by linarith
    obtain ⟨Cρ, hCρs, hCρ⟩ := hCb _ ⟨hρ0, hρR⟩
    have h := (laurent_coeff_norm_le hn (isOpen_euclideanAnnulus 0 0 R) hf hD hAB hr hr2 hsub hCρs hCρ
      (fun ω => by
        obtain ⟨a, b, ha, hb, hab⟩ := hsum _ (show 0 < euclideanNorm (((r + R / 2) / 2) • 𝔢 ω - 0) ∧
          euclideanNorm (((r + R / 2) / 2) • 𝔢 ω - 0) < R by
            rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hρ0.le]; exact ⟨hρ0, hρR⟩)
        rw [← hab]; exact ha.add hb)
      (mul_nonneg hC0 (inv_nonneg.2 (pow_nonneg hr.le _)))
      (mul_nonneg hC0 (inv_nonneg.2 (pow_nonneg hR2.le _)))
      (hsph r hr (by linarith)) (hsph (R / 2) hR2 (by linarith)) k).2
    refine h.trans (le_of_eq ?_)
    obtain ⟨j, hj⟩ : ∃ j, n + k = e + j := ⟨n + k - e, by omega⟩
    rw [hj, Nat.add_sub_cancel_left, pow_add]
    have hre : r ^ e ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    simp only [K]
    ring
  have hlim : Tendsto (fun r : ℝ => K * C * r ^ (n + k - e)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_pow (n + k - e)).tendsto (0 : ℝ)).const_mul (K * C)
    rw [zero_pow (by omega), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * C * r ^ (n + k - e) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 2 by linarith)] with r hr
    exact hle r hr.1 hr.2
  have hz := norm_le_zero_iff.1 (ge_of_tendsto hlim hev)
  exact eq_zero_of_sphereRestrict_polynomialPosition_eq_zero
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
    (sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero hz)

/-- **The Laurent series outside a ball**, `n + 1 ≥ 3`: for `f` monogenic of class `C¹` on `|x| > ρ`,
`f(x) = ∑ₖ A_k(x) + ∑ₖ x B_k(x)/|x|^{n+1+2k}` there, normally convergent on every sphere; if `f → 0` at infinity,
the inner series vanishes, `A_k = 0` [DSS92, II.1.6.4, Theorem 2]. -/
theorem exists_hasSum_laurent_exterior (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : CliffordContDiffOn 1 f {x | ρ < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | ρ < euclideanNorm x}) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) → ∀ k, A k = 0) ∧
      ∀ x, ρ < euclideanNorm x → ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x := by
  have hΩ : IsOpen {x : EuclideanPoint (n + 1) | ρ < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  set r₁ : ℕ → ℝ := fun m => ρ + ((m : ℝ) + 2)⁻¹
  set r₂ : ℕ → ℝ := fun m => ρ + ((m : ℝ) + 2)
  have hm2 : ∀ m : ℕ, (1 : ℝ) < (m : ℝ) + 2 := fun m => by
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hinv : ∀ m : ℕ, ((m : ℝ) + 2)⁻¹ < 1 := fun m => inv_lt_one_of_one_lt₀ (hm2 m)
  have hinv0 : ∀ m : ℕ, 0 < ((m : ℝ) + 2)⁻¹ := fun m => inv_pos.2 (by linarith [hm2 m])
  have hr₁ : ∀ m, 0 < r₁ m := fun m => by simp only [r₁]; linarith [hinv0 m]
  have hρ₀ : ∀ m, ρ + 1 ∈ Ioo (r₁ m) (r₂ m) := fun m => by
    simp only [r₁, r₂, mem_Ioo]; constructor <;> linarith [hinv m, hm2 m]
  have hsubm : ∀ m, euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) (r₁ m) (r₂ m) ⊆
      {x | ρ < euclideanNorm x} := by
    intro m x hx
    have e1 : r₁ m ≤ euclideanNorm (x - 0) := hx.1
    simp only [r₁, sub_zero] at e1
    show ρ < euclideanNorm x
    linarith [hinv0 m]
  obtain ⟨A, B, hAB, hCb, hsum⟩ := exists_hasSum_laurent_iUnion hn hΩ hf hD hr₁ hρ₀ hsubm
  have hexm : ∀ r : ℝ, ρ < r → ∃ m, r ∈ Ioo (r₁ m) (r₂ m) := by
    intro r hr
    obtain ⟨m, hm⟩ := exists_nat_gt (max (r - ρ) (r - ρ)⁻¹)
    refine ⟨m, ?_, ?_⟩
    · show ρ + ((m : ℝ) + 2)⁻¹ < r
      have : ((m : ℝ) + 2)⁻¹ < r - ρ := by
        rw [inv_lt_comm₀ (by linarith [hm2 m]) (by linarith)]
        linarith [le_max_right (r - ρ) (r - ρ)⁻¹]
      linarith
    · show r < ρ + ((m : ℝ) + 2)
      linarith [le_max_left (r - ρ) (r - ρ)⁻¹]
  refine ⟨A, B, hAB, fun hlim k => ?_, fun x hx => ?_⟩
  · -- `A_k = 0`: the outer sphere to infinity
    set K := ‖sphereContinuousL2 (n + 1)‖
    have hK0 : 0 ≤ K := norm_nonneg (sphereContinuousL2 (n + 1))
    -- a bound of `f` on the sphere `|y| = ρ + 1/2`
    have hsphc : ∀ r, ρ < r → ∃ M, 0 ≤ M ∧ ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (r • 𝔢 ω)‖ ≤ M :=
      fun r hr => by
        have hcont : Continuous fun ω : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 ω) := by
          refine (show ContDiffOn ℝ 1 (cliffordCoordinates f) {x | ρ < euclideanNorm x} from hf).continuousOn.comp_continuous
            (by fun_prop) fun ω => ?_
          show ρ < euclideanNorm (r • 𝔢 ω)
          rw [euclideanNorm_smul_euclideanSpaceEquiv (hρ.le.trans hr.le)]; exact hr
        obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
        exact ⟨max M 0, le_max_right _ _, fun ω => (hM ω trivial).trans (le_max_left _ _)⟩
    obtain ⟨M₁, hM₁0, hM₁⟩ := hsphc (ρ + 1 / 2) (by linarith)
    have hle : ∀ ε > 0, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * ε := by
      intro ε hε
      obtain ⟨t, ht, hts⟩ := Filter.mem_cocompact.1 (hlim.eventually (Metric.closedBall_mem_nhds _ hε))
      obtain ⟨T, hT₀⟩ := ht.exists_bound_of_continuousOn continuous_euclideanNorm.continuousOn
      set R₂ := max (ρ + 1) (|T| + 1)
      have hR₂ : ρ + 1 ≤ R₂ := le_max_left _ _
      have hR₂T : |T| + 1 ≤ R₂ := le_max_right _ _
      have hR₂1 : 1 ≤ R₂ := by linarith [abs_nonneg T]
      have hM₂ : ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (R₂ • 𝔢 ω)‖ ≤ ε := fun ω => by
        have hn' : euclideanNorm (R₂ • 𝔢 ω) = R₂ :=
          euclideanNorm_smul_euclideanSpaceEquiv (by linarith) ω
        have hyt : R₂ • 𝔢 ω ∉ t := fun hy => by
          have := hT₀ _ hy
          rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _), hn'] at this
          linarith [le_abs_self T]
        simpa [dist_zero_right] using hts hyt
      have h12 : ρ + 1 / 2 < R₂ := by linarith
      have hsub : euclideanClosedAnnulus (0 : EuclideanPoint (n + 1)) (ρ + 1 / 2) R₂ ⊆
          {x | ρ < euclideanNorm x} := fun x hx => by
        have e1 : ρ + 1 / 2 ≤ euclideanNorm (x - 0) := hx.1
        rw [sub_zero] at e1
        show ρ < euclideanNorm x; linarith
      have hmid : ρ < (ρ + 1 / 2 + R₂) / 2 := by linarith
      obtain ⟨m, hm⟩ := hexm _ hmid
      obtain ⟨C, hCs, hCρ⟩ := hCb m _ hm
      have hb := (laurent_coeff_norm_le hn hΩ hf hD hAB (by linarith) h12 hsub hCs hCρ
        (fun ω => by
          obtain ⟨a, b, ha, hb, hab⟩ := hsum m _ (show r₁ m < euclideanNorm
            ((((ρ + 1 / 2) + R₂) / 2) • 𝔢 ω - 0) ∧ euclideanNorm ((((ρ + 1 / 2) + R₂) / 2) • 𝔢 ω - 0) < r₂ m by
              rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv (by linarith)]; exact hm)
          rw [← hab]; exact ha.add hb)
        hM₁0 hε.le hM₁ hM₂ k).1
      refine hb.trans ?_
      have hpow : R₂⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hR₂1)
      calc R₂⁻¹ ^ k * (K * ε) ≤ 1 * (K * ε) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg hK0 hε.le)
        _ = K * ε := one_mul _
    have h0 : ‖sphereRestrictL2 (n + 1) (A k)‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
      rcases eq_or_lt_of_le hK0 with hK | hK
      · have := hle 1 one_pos; rw [← hK, zero_mul] at this; linarith
      · have := hle (ε / K) (div_pos hε hK)
        rw [mul_div_cancel₀ _ hK.ne'] at this; linarith
    exact sphereRestrict_injOn_homogeneous (by omega) ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
      (Submodule.zero_mem _) ((sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero
        (norm_eq_zero.1 h0)).trans (map_zero _).symm)
  · obtain ⟨m, hm⟩ := hexm _ hx
    exact hsum m x (show r₁ m < euclideanNorm (x - 0) ∧ euclideanNorm (x - 0) < r₂ m by
      rw [sub_zero]; exact hm)

/-! ## The residue -/

local notation "𝕄" => cliffordMulCoord (n + 1)

/-- The flux of one Laurent term through the sphere of radius `r`: `r^n ∫ ω (A(rω) + rω B(rω)/r^{n+1+2k}) dσ =
−r^{−k} σ B(0)`, the inner part `r^{n+k} ∫ ω A(ω)` vanishing by the mean-value property of `x A`. -/
theorem integral_laurentTerm_flux {k : ℕ} {A B : CliffordPolynomial (n + 1)}
    (hA : A ∈ homogeneousMonogenicSubmodule (n + 1) k) (hB : B ∈ homogeneousMonogenicSubmodule (n + 1) k)
    {r : ℝ} (hr : 0 < r) :
    ∫ u, r ^ n • 𝕄 (𝔈 (ι (𝔢 u))) (laurentTerm A B k (r • 𝔢 u)) ∂sphereMeasure (n + 1) =
      -((r ^ k)⁻¹ * (sphereMeasure (n + 1)).real univ) • 𝔈 (cliffordPolynomialRealize (n + 1) B 0) := by
  have hAh := ((mem_homogeneousMonogenicSubmodule _).1 hA).1
  have hBh := ((mem_homogeneousMonogenicSubmodule _).1 hB).1
  have hpt : ∀ u : unitSphere (n + 1), r ^ n • 𝕄 (𝔈 (ι (𝔢 u))) (laurentTerm A B k (r • 𝔢 u)) =
      𝔈 (r ^ (n + k) • sphereRestrict (n + 1) (polynomialPosition A) u -
        (r ^ k)⁻¹ • sphereRestrict (n + 1) B u) := fun u => by
    have hunit : ∑ j, 𝔢 (u : EuclideanSpace ℝ (Fin (n + 1))) j ^ 2 = 1 := sum_sq_of_mem_unitSphere u.2
    rw [laurentTerm, realize_smul_eq_smul_sphereRestrict hAh, outerTerm_eq hBh hr, ← map_add,
      cliffordMulCoord_apply, ← map_smul]
    congr 1
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
      mul_add, mul_smul_comm, ← mul_assoc, ι_mul_ι_self_of_unit hunit, neg_one_mul, smul_add, smul_smul,
      smul_neg, sub_eq_add_neg]
    congr 1
    · rw [pow_add]
    · have hr0 := hr.ne'
      rw [show r ^ n * (r ^ (n + k))⁻¹ = (r ^ k)⁻¹ by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr0), one_mul]]
  simp only [hpt]
  have hc1 : Continuous (sphereCoordinates (sphereRestrict (n + 1) (polynomialPosition A))) :=
    continuous_sphereCoordinates_sphereRestrict _
  have hc2 : Continuous (sphereCoordinates (sphereRestrict (n + 1) B)) :=
    continuous_sphereCoordinates_sphereRestrict _
  have hint : ∫ u, 𝔈 (r ^ (n + k) • sphereRestrict (n + 1) (polynomialPosition A) u -
      (r ^ k)⁻¹ • sphereRestrict (n + 1) B u) ∂sphereMeasure (n + 1) =
      𝔈 (sphereIntegral fun u => r ^ (n + k) • sphereRestrict (n + 1) (polynomialPosition A) u -
        (r ^ k)⁻¹ • sphereRestrict (n + 1) B u) := by
    rw [euclideanCliffordCoordinateEquiv_sphereIntegral]; rfl
  have hsc : ∀ (c : ℝ) (F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1)),
      sphereCoordinates (fun u => c • F u) = c • sphereCoordinates F := fun c F => by
    funext u; simp [sphereCoordinates_apply]
  have i1 : Integrable (sphereCoordinates fun u =>
      r ^ (n + k) • sphereRestrict (n + 1) (polynomialPosition A) u) (sphereMeasure (n + 1)) := by
    rw [hsc]; exact integrable_sphereMeasure_of_continuous (hc1.const_smul _)
  have i2 : Integrable (sphereCoordinates fun u => (r ^ k)⁻¹ • sphereRestrict (n + 1) B u)
      (sphereMeasure (n + 1)) := by
    rw [hsc]; exact integrable_sphereMeasure_of_continuous (hc2.const_smul _)
  rw [hint, sphereIntegral_sub i1 i2, sphereIntegral_smul, sphereIntegral_smul,
    sphereIntegral_sphereRestrict_of_polynomialHarmonic (polynomialHarmonic_polynomialPosition hA),
    sphereIntegral_sphereRestrict_of_polynomialHarmonic (PolynomialMonogenic.polynomialHarmonic B
      ((mem_homogeneousMonogenicSubmodule _).1 hB).2),
    cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothPosition, map_zero, zero_mul, smul_zero, zero_sub, map_neg, map_smul, smul_smul, neg_smul]

/-- **The residue** [BDS82, 12.4.1, p. 100]: for a Laurent series converging normally to `f` on the sphere
`|x| = r`, the flux `∫_{|y|=r} dσ_y f(y)` is `−σ(S^n) B₀`, the coefficient of `E(x) = −x/(σ |x|^{n+1})` in the
singular part `x B₀/|x|^{n+1} = E(x) (−σ B₀)`; independent of `r`. -/
theorem ballFluxMul_one_eq_residue {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) {r : ℝ} (hr : 0 < r)
    {C : ℕ → ℝ} (hCs : Summable C)
    (hCb : ∀ k (ω : unitSphere (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (r • 𝔢 ω))‖ ≤ C k ∧
      ‖𝔈 ((euclideanNorm (r • 𝔢 ω) ^ (n + 1 + 2 * k))⁻¹ •
        (ι (r • 𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (r • 𝔢 ω)))‖ ≤ C k)
    (hsum : ∀ ω : unitSphere (n + 1), HasSum (fun k => laurentTerm (A k) (B k) k (r • 𝔢 ω))
      (cliffordCoordinates f (r • 𝔢 ω))) :
    ballFluxMul 0 r (fun _ => 1) f =
      -((sphereMeasure (n + 1)).real univ • 𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0)) := by
  have hflux : ballFluxMul 0 r (fun _ => 1) f =
      ∫ u, r ^ n • 𝕄 (𝔈 (ι (𝔢 u))) (cliffordCoordinates f (r • 𝔢 u)) ∂sphereMeasure (n + 1) := by
    unfold ballFluxMul
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [cliffordCoordinates_apply, one_mul, zero_add, cliffordMulCoord_apply]
  have hιc : Continuous fun u : unitSphere (n + 1) => 𝔈 (ι (𝔢 u)) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨Kι, hKι⟩ := isCompact_univ.exists_bound_of_continuousOn hιc.continuousOn
  have hterm : ∀ k (u : unitSphere (n + 1)), laurentTerm (A k) (B k) k (r • 𝔢 u) =
      r ^ k • sphereCoordinates (sphereRestrict (n + 1) (A k)) u +
        (r ^ (n + k))⁻¹ • sphereCoordinates (sphereRestrict (n + 1) (polynomialPosition (B k))) u :=
    fun k u => by
      rw [laurentTerm, realize_smul_eq_smul_sphereRestrict ((mem_homogeneousMonogenicSubmodule _).1
        (hAB k).1).1, outerTerm_eq ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1 hr,
        map_smul, map_smul]
      rfl
  have hmeas : ∀ k, Continuous fun u : unitSphere (n + 1) =>
      r ^ n • 𝕄 (𝔈 (ι (𝔢 u))) (laurentTerm (A k) (B k) k (r • 𝔢 u)) := fun k => by
    simp only [hterm]
    refine Continuous.const_smul (((𝕄).continuous.comp hιc).clm_apply ?_) (r ^ n)
    exact ((continuous_sphereCoordinates_sphereRestrict (A k)).const_smul (r ^ k)).add
      ((continuous_sphereCoordinates_sphereRestrict (polynomialPosition (B k))).const_smul
        ((r ^ (n + k))⁻¹))
  have h := hasSum_integral_of_dominated_convergence (μ := sphereMeasure (n + 1))
    (fun k _ => r ^ n * (‖𝕄‖ * (Kι * (C k + C k))))
    (fun k => (hmeas k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun u => by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _)]
      refine mul_le_mul_of_nonneg_left (((𝕄).le_opNorm₂ _ _).trans ?_) (pow_nonneg hr.le _)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hKι u trivial) ?_ (norm_nonneg _)
        ((norm_nonneg _).trans (hKι u trivial))) (𝕄).opNorm_nonneg
      exact (norm_add_le _ _).trans (add_le_add (hCb k u).1 (hCb k u).2))
    (Eventually.of_forall fun u => ((hCs.add hCs).mul_left (‖𝕄‖ * Kι)).mul_left (r ^ n) |>.congr
      fun k => by ring)
    (integrable_const _)
    (Eventually.of_forall fun u => by
      have := (hsum u).mapL ((r ^ n) • 𝕄 (𝔈 (ι (𝔢 u))))
      simpa only [FunLike.coe_smul, Pi.smul_apply] using this)
  rw [hflux]
  refine (h.unique ?_)
  have hB0 : ∀ k, k ≠ 0 → cliffordPolynomialRealize (n + 1) (B k) 0 = 0 := fun k hk => by
    have := cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1 (0 : ℝ) (0 : EuclideanPoint (n + 1))
    rw [smul_zero, zero_pow hk, zero_smul] at this
    exact this
  have hsingle := hasSum_single (f := fun k => ∫ u, r ^ n • 𝕄 (𝔈 (ι (𝔢 u)))
    (laurentTerm (A k) (B k) k (r • 𝔢 u)) ∂sphereMeasure (n + 1)) 0 fun k hk => by
      rw [integral_laurentTerm_flux (hAB k).1 (hAB k).2 hr, hB0 k hk, map_zero, smul_zero]
  rw [integral_laurentTerm_flux (hAB 0).1 (hAB 0).2 hr, pow_zero, inv_one, one_mul, neg_smul] at hsingle
  exact hsingle

/-- The flux about `a` is the flux about `0` of the translate. -/
theorem ballFluxMul_translate (a : EuclideanPoint (n + 1)) (r : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul a r g f = ballFluxMul 0 r (fun y => g (y + a)) (fun y => f (y + a)) := by
  unfold ballFluxMul
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, zero_add, add_comm a]

/-- **The residue theorem** [BDS82, 12.4.3, p. 101], `n + 1 ≥ 3`: for `f` monogenic of class `C¹` near a closed
ball minus finitely many points `a_j`, with disjoint closed balls `|y − a_j| ≤ r_j` inside,
`∫_{|y−c|=R} dσ f = −σ(S^n) ∑_j B_{j,0}`, `B_{j,0}` the constant of the singular part of the Laurent series of
`f` about `a_j`, i.e. the sum of the residues. -/
theorem ballFluxMul_one_eq_sum_residues (hn : 2 ≤ n) {κ : Type*} (s : Finset κ)
    {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) {a : κ → EuclideanPoint (n + 1)} {r : κ → ℝ}
    (hr : ∀ j ∈ s, 0 < r j) (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) :
    ∃ A B : κ → ℕ → CliffordPolynomial (n + 1),
      (∀ j ∈ s, ∀ k, A j k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        B j k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ j ∈ s, ∀ x ∈ euclideanAnnulus (a j) 0 (r j), ∃ α β,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A j k) (x - a j))) α ∧
        HasSum (fun k => 𝔈 ((euclideanNorm (x - a j) ^ (n + 1 + 2 * k))⁻¹ •
          (ι (x - a j) * cliffordPolynomialRealize (n + 1) (B j k) (x - a j)))) β ∧
        α + β = cliffordCoordinates f x) ∧
      ballFluxMul c R (fun _ => 1) f =
        -((sphereMeasure (n + 1)).real univ • ∑ j ∈ s, 𝔈 (cliffordPolynomialRealize (n + 1) (B j 0) 0)) := by
  classical
  -- `f` near each punctured closed ball
  have hpunct : ∀ j ∈ s, euclideanClosedBall (a j) (r j) \ {a j} ⊆ U := fun j hj y hy => by
    refine hsub ⟨euclideanBall_subset_euclideanClosedBall c R (hin j hj hy.1), ?_⟩
    rintro ⟨i, hi, rfl⟩
    by_cases hij : i = j
    · subst hij; exact hy.2 rfl
    · have hmem : a i ∈ euclideanClosedBall (a i) (r i) := show euclideanNorm (a i - a i) ≤ r i by
        rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
          simp [euclideanNorm, euclideanNormSq]]; exact (hr i hi).le
      exact Set.disjoint_left.1 (hdisj i hi j hj hij) hmem hy.1
  -- the translates are monogenic on the punctured ball
  have hg : ∀ j ∈ s, CliffordContDiffOn 1 (fun y => f (y + a j)) (euclideanAnnulus 0 0 (r j)) ∧
      EqOn (smoothDirac fun y => f (y + a j)) 0 (euclideanAnnulus 0 0 (r j)) := fun j hj => by
    have hmaps : MapsTo (fun y : EuclideanPoint (n + 1) => y + a j) (euclideanAnnulus 0 0 (r j)) U :=
      fun y hy => by
        have hy' : 0 < euclideanNorm (y - 0) ∧ euclideanNorm (y - 0) < r j := hy
        rw [sub_zero] at hy'
        refine hpunct j hj ⟨show euclideanNorm (y + a j - a j) ≤ r j by
          rw [add_sub_cancel_right]; exact hy'.2.le, fun h => ?_⟩
        have : y = 0 := by simpa using h
        rw [this, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
          simp [euclideanNorm, euclideanNormSq]] at hy'
        exact lt_irrefl 0 hy'.1
    refine ⟨?_, fun y hy => ?_⟩
    · unfold CliffordContDiffOn
      have : cliffordCoordinates (fun y => f (y + a j)) = cliffordCoordinates f ∘ fun y => y + a j := rfl
      rw [this]
      exact (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).comp
        (contDiff_id.add contDiff_const).contDiffOn hmaps
    · rw [smoothDirac_comp_add]; exact hD (hmaps hy)
  choose! A B hAB hCb hsum using fun j (hj : j ∈ s) =>
    exists_hasSum_laurent_punctured_ball hn (hr j hj) (hg j hj).1 (hg j hj).2
  refine ⟨A, B, hAB, fun j hj x hx => ?_, ?_⟩
  · have hx' : x - a j ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 (r j) := by
      show 0 < euclideanNorm (x - a j - 0) ∧ euclideanNorm (x - a j - 0) < r j
      rw [sub_zero]; exact hx
    obtain ⟨α, β, hα, hβ, hαβ⟩ := hsum j hj _ hx'
    refine ⟨α, β, hα, hβ, ?_⟩
    rw [hαβ, cliffordCoordinates_apply, cliffordCoordinates_apply, sub_add_cancel]
  -- the residue theorem in flux form, then each flux at half the radius
  have hDg1 : ∀ V : Set (EuclideanPoint (n + 1)),
      EqOn (smoothRightDirac fun _ : EuclideanPoint (n + 1) => (1 : EuclideanCliffordAlgebra (n + 1))) 0 V :=
    fun V y _ => by simp [smoothRightDirac, smoothPartial_const]
  have h1c : ∀ V : Set (EuclideanPoint (n + 1)),
      CliffordContDiffOn 1 (fun _ : EuclideanPoint (n + 1) => (1 : EuclideanCliffordAlgebra (n + 1))) V :=
    fun V => by unfold CliffordContDiffOn; exact contDiffOn_const
  rw [ballFluxMul_eq_sum_ballFluxMul s hR hr hin hdisj hU hsub (h1c U) hf (hDg1 U) hD, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hrj := hr j hj
  -- shrink to radius `r_j / 2`
  have hann : ballFluxMul (a j) (r j) (fun _ => 1) f = ballFluxMul (a j) (r j / 2) (fun _ => 1) f :=
    ballFluxMul_eq_ballFluxMul_of_annulus (by linarith) (by linarith) hU
      (fun y hy => hpunct j hj ⟨hy.2, fun h => by
        have := hy.1
        rw [show y = a j from h, sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
          simp [euclideanNorm, euclideanNormSq]] at this
        linarith⟩) (h1c U) hf (hDg1 U) hD
  rw [hann, ballFluxMul_translate]
  obtain ⟨C, hCs, hCρ⟩ := hCb j hj (r j / 2) ⟨by linarith, by linarith⟩
  exact ballFluxMul_one_eq_residue (hAB j hj) (by linarith) hCs hCρ fun ω => by
    have hpos : (r j / 2) • 𝔢 ω ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 (r j) := by
      show 0 < euclideanNorm ((r j / 2) • 𝔢 ω - 0) ∧ euclideanNorm ((r j / 2) • 𝔢 ω - 0) < r j
      rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv (by linarith)]
      constructor <;> linarith
    obtain ⟨α, β, hα, hβ, hαβ⟩ := hsum j hj _ hpos
    rw [← hαβ]; exact hα.add hβ


/-- A nonzero point is `|x|` times a point of the unit sphere. -/
theorem exists_eq_euclideanNorm_smul (x : EuclideanPoint (n + 1)) (hx : x ≠ 0) :
    ∃ ω : unitSphere (n + 1), x = euclideanNorm x • 𝔢 ω := by
  have hy : ‖(𝔢).symm x‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact fun h => hx (by simpa using congrArg 𝔢 h)
  refine ⟨⟨‖(𝔢).symm x‖⁻¹ • (𝔢).symm x, mem_unitSphere_iff.2 ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy]
  · rw [← norm_euclideanSpaceEquiv_symm, ← map_smul, smul_smul, mul_inv_cancel₀ hy, one_smul,
      ContinuousLinearEquiv.apply_symm_apply]

/-- **The residue at a simple pole** [BDS82, 12.4.2, p. 101], `p = 0`: if `|f(x)| ≤ C |x|^{−n}` on the punctured
ball `0 < |x| < R`, the singular part of the Laurent series of `f` about `0` is `x B₀/|x|^{n+1}` alone, and
`|x|^{n−1} x f(x) → −B₀` as `x → 0`; the residue `−σ(S^n) B₀` (`ballFluxMul_one_eq_residue`) is a limit. -/
theorem tendsto_residue_of_norm_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 0 R)) {C : ℝ} (hC0 : 0 ≤ C)
    (hbd : ∀ x ∈ euclideanAnnulus 0 0 R, ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm x ^ n)⁻¹) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧ (∀ k, 0 < k → B k = 0) ∧
      (∀ x ∈ euclideanAnnulus 0 0 R, ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = cliffordCoordinates f x) ∧
      Tendsto (fun x => euclideanNorm x ^ (n - 1) • 𝔈 (ι x * f x)) (𝓝[≠] 0)
        (𝓝 (-𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0))) := by
  obtain ⟨A, B, hAB, hCb, hB0, hsum⟩ := laurent_outer_eq_zero_of_norm_le hn hR hf hD hC0 (e := n) hbd
  refine ⟨A, B, hAB, fun k hk => hB0 k (by omega), hsum, ?_⟩
  -- the regular part is bounded near `0`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = R / 2 := ⟨_, rfl⟩
  have hρ : ρ ∈ Ioo 0 R := by rw [hρdef]; constructor <;> linarith
  obtain ⟨Cs, hCs, hCsb⟩ := hCb ρ hρ
  have hreg : ∀ x ∈ euclideanAnnulus 0 0 ρ, ∀ a,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a → ‖a‖ ≤ ∑' k, Cs k := by
    intro x hx a ha
    have hx0 : x ≠ 0 := fun h => by
      have := hx.1; rw [h, sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simp [euclideanNorm, euclideanNormSq]] at this; exact lt_irrefl _ this
    obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul x hx0
    have hxn : euclideanNorm x < ρ := by simpa using hx.2
    have hxp : 0 < euclideanNorm x := by simpa using hx.1
    refine ha.norm_le_of_bounded hCs.hasSum fun k => ?_
    have hAk := ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
    have hsc : x = (euclideanNorm x / ρ) • (ρ • 𝔢 ω) := by
      rw [smul_smul, div_mul_cancel₀ _ hρ.1.ne']; exact hω
    rw [hsc, cliffordPolynomialRealize_smul_of_mem_homogeneous hAk, map_smul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (div_nonneg hxp.le hρ.1.le) k)]
    calc (euclideanNorm x / ρ) ^ k * ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖
        ≤ 1 * Cs k := by
          refine mul_le_mul (pow_le_one₀ (div_nonneg hxp.le hρ.1.le) ((div_le_one hρ.1).2 hxn.le)) (hCsb k ω).1
            (norm_nonneg _) zero_le_one
      _ = Cs k := one_mul _
  -- the Clifford product with `x` in coordinates
  obtain ⟨K, hK⟩ : ∃ K, K = ‖cliffordMulCoord (n + 1)‖ * ‖cliffordVectorCoord (n + 1)‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hmul : ∀ x y, ‖𝔈 (ι x * y)‖ ≤ K * euclideanNorm x * ‖𝔈 y‖ := fun x y => by
    rw [← cliffordMulCoord_apply, hK]
    calc ‖cliffordMulCoord (n + 1) (𝔈 (ι x)) (𝔈 y)‖
        ≤ ‖cliffordMulCoord (n + 1)‖ * ‖𝔈 (ι x)‖ * ‖𝔈 y‖ := (cliffordMulCoord (n + 1)).le_opNorm₂ _ _
      _ ≤ ‖cliffordMulCoord (n + 1)‖ * (‖cliffordVectorCoord (n + 1)‖ * euclideanNorm x) * ‖𝔈 y‖ := by
          gcongr
          exact ((cliffordVectorCoord (n + 1)).le_opNorm x).trans
            (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm x) (norm_nonneg _))
      _ = _ := by ring
  -- the singular part times `|x|^{n−1} x` is `−B₀`
  have hB0c : ∀ x, cliffordPolynomialRealize (n + 1) (B 0) x = cliffordPolynomialRealize (n + 1) (B 0) 0 :=
    fun x => by
      have := cliffordPolynomialRealize_smul_of_mem_homogeneous
        ((mem_homogeneousMonogenicSubmodule _).1 (hAB 0).2).1 0 x
      rw [zero_smul, pow_zero, one_smul] at this
      exact this.symm
  have hkey : ∀ x ∈ euclideanAnnulus 0 0 ρ, ‖euclideanNorm x ^ (n - 1) • 𝔈 (ι x * f x) -
      -𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0)‖ ≤ K * (∑' k, Cs k) * euclideanNorm x ^ n := by
    intro x hx
    have hxp : 0 < euclideanNorm x := by simpa using hx.1
    have hxR : x ∈ euclideanAnnulus 0 0 R := ⟨hx.1, hx.2.trans (by rw [hρdef]; linarith)⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hsum x hxR
    have hbv : b = 𝔈 ((euclideanNorm x ^ (n + 1))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B 0) x)) := by
      refine hb.unique ?_
      convert hasSum_single (f := fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) 0 fun k hk => by
          rw [hB0 k (by omega)]; simp using 1
    have hfx : f x = (𝔈).symm a + (euclideanNorm x ^ (n + 1))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B 0) 0) := by
      rw [← hB0c x, ← LinearEquiv.symm_apply_apply (𝔈) (f x)]
      change (𝔈).symm (cliffordCoordinates f x) = _
      rw [← hab, hbv, map_add, LinearEquiv.symm_apply_apply]
    have hsing : euclideanNorm x ^ (n - 1) • 𝔈 (ι x * ((euclideanNorm x ^ (n + 1))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B 0) 0))) = -𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0) := by
      have hsq : ι x * ι x = -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra (n + 1)) := by
        rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, sq_euclideanNorm,
          euclideanNormSq, Algebra.algebraMap_eq_smul_one]
      rw [mul_smul_comm, ← mul_assoc, hsq, smul_mul_assoc, one_mul, smul_smul, map_smul, smul_smul,
        ← neg_one_smul ℝ (𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0))]
      congr 1
      have hx0 : euclideanNorm x ≠ 0 := hxp.ne'
      obtain ⟨t, ht⟩ : ∃ t, t = euclideanNorm x := ⟨_, rfl⟩
      rw [← ht] at hx0 ⊢
      rw [show t ^ (n + 1) = t ^ (n - 1) * t ^ 2 by rw [← pow_add]; congr 1; omega]
      field_simp
    rw [hfx, mul_add, map_add, smul_add, hsing, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hxp.le _)]
    have hmn : euclideanNorm x ^ n = euclideanNorm x ^ (n - 1) * euclideanNorm x := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    calc euclideanNorm x ^ (n - 1) * ‖𝔈 (ι x * (𝔈).symm a)‖
        ≤ euclideanNorm x ^ (n - 1) * (K * euclideanNorm x * (∑' k, Cs k)) := by
          gcongr
          refine (hmul x _).trans ?_
          rw [LinearEquiv.apply_symm_apply]
          gcongr
          exact hreg x hx a ha
      _ = _ := by rw [hmn]; ring
  -- squeeze
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcont : Tendsto (fun x : EuclideanPoint (n + 1) => K * (∑' k, Cs k) * euclideanNorm x ^ n)
      (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : EuclideanPoint (n + 1) => euclideanNorm x) (𝓝 0) (𝓝 0) := by
      have := (continuous_euclideanNorm (n := n + 1)).tendsto 0
      rwa [show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simp [euclideanNorm, euclideanNormSq]] at this
    have := ((h0.pow n).const_mul (K * ∑' k, Cs k)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [zero_pow (by omega), mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hcont
  have hball : ∀ᶠ x in 𝓝[≠] (0 : EuclideanPoint (n + 1)), euclideanNorm x < ρ := by
    have h0 : Tendsto (fun x : EuclideanPoint (n + 1) => euclideanNorm x) (𝓝 0) (𝓝 0) := by
      have := (continuous_euclideanNorm (n := n + 1)).tendsto 0
      rwa [show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simp [euclideanNorm, euclideanNormSq]] at this
    exact nhdsWithin_le_nhds (h0.eventually (gt_mem_nhds hρ.1))
  filter_upwards [hball, self_mem_nhdsWithin] with x hx hx0
  refine hkey x ⟨?_, by simpa using hx⟩
  rw [sub_zero, ← norm_euclideanSpaceEquiv_symm]
  exact norm_pos_iff.2 fun h => hx0 (by simpa using congrArg 𝔢 h)


/-- **A pole need not explode** [BDS82, 12.3.13, Remark, p. 100], `n + 1 ≥ 3`: the inversion `F = I* P` of the inner
spherical monogenic `P = e₁ x₀ + e₀ x₁`, the outer term `x P(x)/|x|^{n+3}`, is monogenic on `ℝ^{n+1} ∖ {0}`, vanishes
on the `x₂`-axis, and is `t^{−(n+1)} e₀ e₁` at `t e₀`, `e₀ e₁ ≠ 0`. -/
theorem exists_pole_eq_zero_on_axis (hn : 2 ≤ n) :
    ∃ F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenicOnNhd F {0}ᶜ ∧
      (∀ t : ℝ, F (t • standardBasisVector ⟨2, by omega⟩) = 0) ∧
      ∃ a : EuclideanCliffordAlgebra (n + 1), a ≠ 0 ∧
        ∀ t : ℝ, 0 < t → F (t • standardBasisVector 0) = (t ^ (n + 1))⁻¹ • a := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (n + 1), i = 0 := ⟨_, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin (n + 1), i = ⟨1, by omega⟩ := ⟨_, rfl⟩
  have h01 : i₀ ≠ i₁ := by rw [hi₀, hi₁]; exact fun h => by simpa using congrArg Fin.val h
  obtain ⟨e, he⟩ : ∃ e : Fin (n + 1) → EuclideanCliffordAlgebra (n + 1),
      e = fun i => ι (standardBasisVector i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : CliffordPolynomial (n + 1),
      P = CliffordPolynomial.tmul (e i₁) (MvPolynomial.X i₀) + CliffordPolynomial.tmul (e i₀) (MvPolynomial.X i₁) :=
    ⟨_, rfl⟩
  have hPm : PolynomialMonogenic P := by
    rw [PolynomialMonogenic, hP, polynomialDirac_add, polynomialDirac_tmul_X, polynomialDirac_tmul_X,
      show CliffordPolynomial.ofClifford (ι (standardBasisVector i₀) * e i₁) +
          CliffordPolynomial.ofClifford (ι (standardBasisVector i₁) * e i₀) =
          CliffordPolynomial.ofClifford (ι (standardBasisVector i₀) * e i₁ + ι (standardBasisVector i₁) * e i₀) from
        (TensorProduct.add_tmul _ _ _).symm, he]
    simp only
    rw [show ι (standardBasisVector i₀) * ι (standardBasisVector i₁) +
        ι (standardBasisVector i₁) * ι (standardBasisVector i₀) = 0 from
      (standardCliffordFrame (n + 1)).gen_anticommute h01]
    exact CliffordPolynomial.ofClifford_zero
  have hreal : ∀ z, cliffordPolynomialRealize (n + 1) P z = z i₀ • e i₁ + z i₁ • e i₀ := fun z => by
    rw [hP, map_add, Pi.add_apply, cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, MvPolynomial.eval_X,
      MvPolynomial.eval_X]
  refine ⟨smoothInversion (cliffordPolynomialRealize (n + 1) P),
    (polynomialMonogenic_realize_smoothMonogenic hPm).smoothInversion, fun t => ?_,
    e i₀ * e i₁, ?_, fun t ht => ?_⟩
  · simp only [smoothInversion, hreal, inversionMap, Pi.smul_apply, standardBasisVector, smul_eq_mul]
    rw [Pi.single_eq_of_ne (by rw [hi₀]; exact fun h => by simpa using congrArg Fin.val h),
      Pi.single_eq_of_ne (by rw [hi₁]; exact fun h => by simpa using congrArg Fin.val h)]
    simp
  · intro h0
    have hsq : ∀ i : Fin (n + 1), e i * e i = -1 := fun i => by
      rw [he, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector]
      simp
    have h1 : (e i₀ * e i₁) * (e i₁ * e i₀) = 1 := by
      rw [mul_assoc, ← mul_assoc (e i₁), hsq, neg_one_mul, mul_neg, hsq, neg_neg]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · have hi : (0 : Fin (n + 1)) = i₀ := hi₀.symm
    rw [hi]
    have h1s : euclideanNormSq (standardBasisVector i₀) = 1 := by
      simp [euclideanNormSq, standardBasisVector, Pi.single_apply]
    have hns : euclideanNormSq (t • standardBasisVector i₀) = t ^ 2 := by
      rw [euclideanNormSq_smul, h1s, mul_one]
    have hv0 : (t • standardBasisVector i₀) i₀ = t := by simp [standardBasisVector]
    have hv1 : (t • standardBasisVector i₀) i₁ = 0 := by simp [standardBasisVector, h01.symm]
    have hpow : (t ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) = (t ^ (n + 1))⁻¹ := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, show ((2 : ℕ) : ℝ) * (-((n + 1 : ℕ) : ℝ) / 2) =
        -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg ht.le, Real.rpow_natCast]
    simp only [smoothInversion, hreal, inversionMap, hns, hv0, hv1, cauchyKernel_eq_smul_ι, hpow, map_smul,
      zero_mul, zero_smul, add_zero]
    rw [he]
    simp only
    rw [smul_mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    field_simp


/-- **The regular part at a pole is monogenic across it** [BDS82, 12.3.5, p. 95], `n + 1 ≥ 3`: if
`|f(x)| ≤ C |x|^{−(n+s)}` on `0 < |x| < R`, then `f = g + ∑_{k ≤ s} I* B_k` there, `I* B_k = x B_k/|x|^{n+1+2k}` the
singular part, `B_k` homogeneous monogenic, and `g` monogenic on the whole ball `|x| < R`. -/
theorem exists_regular_part_of_norm_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 0 R)) {C : ℝ} (hC0 : 0 ≤ C) {s : ℕ}
    (hbd : ∀ x ∈ euclideanAnnulus 0 0 R, ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm x ^ (n + s))⁻¹) :
    ∃ B : ℕ → CliffordPolynomial (n + 1), (∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 2 g (euclideanBall 0 R) ∧ EqOn (smoothDirac g) 0 (euclideanBall 0 R) ∧
        ∀ x ∈ euclideanAnnulus 0 0 R,
          f x = g x + ∑ k ∈ Finset.range (s + 1), smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) x := by
  obtain ⟨A, B, hAB, hCb, hB0, hsum⟩ := laurent_outer_eq_zero_of_norm_le hn hR hf hD hC0 (e := n + s) hbd
  refine ⟨B, fun k => (hAB k).2, ?_⟩
  have hsn : 2 ≤ n + 1 := by omega
  have hnorm0 : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by simp [euclideanNorm, euclideanNormSq]
  have hne0 : ∀ x : EuclideanPoint (n + 1), x ≠ 0 → 0 < euclideanNorm x := fun x hx => by
    rw [← norm_euclideanSpaceEquiv_symm]
    exact norm_pos_iff.2 fun h => hx (by simpa using congrArg 𝔢 h)
  -- the singular part
  obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun x => ∑ k ∈ Finset.range (s + 1), smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) x :=
    ⟨_, rfl⟩
  have hGm : SmoothMonogenicOnNhd G {0}ᶜ := by
    rw [hGdef]
    intro x hx
    induction s + 1 with
    | zero => simpa using smoothMonogenicAt_zero
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((polynomialMonogenic_realize_smoothMonogenic
        ((mem_homogeneousMonogenicSubmodule _).1 (hAB m).2).2).smoothInversion x hx)
  -- the regular part off the pole
  obtain ⟨g₀, hg₀def⟩ : ∃ g₀ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      g₀ = fun x => f x + (-1 : ℝ) • G x := ⟨_, rfl⟩
  have hU : IsOpen (euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R) := isOpen_euclideanAnnulus _ 0 R
  have hfm := smoothMonogenicOnNhd_of_cliffordContDiffOn_one hsn hU hf hD
  have hBall : euclideanBall (0 : EuclideanPoint (n + 1)) R \ {0} = euclideanAnnulus 0 0 R := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [sub_zero]; exact hne0 x h2, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h2, fun h => ?_⟩
      rw [h, sub_zero, hnorm0] at h1
      exact lt_irrefl _ h1
  have hgm : SmoothMonogenicOnNhd g₀ (euclideanAnnulus 0 0 R) := fun x hx => by
    rw [hg₀def]
    have hx0 : x ≠ 0 := by
      rw [← hBall] at hx; exact hx.2
    exact (hfm x hx).add ((hGm x hx0).real_smul (-1))
  obtain ⟨hgs, hgD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hgm
  -- bounded near the pole
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = R / 2 := ⟨_, rfl⟩
  have hρ : ρ ∈ Ioo 0 R := by rw [hρdef]; constructor <;> linarith
  obtain ⟨Cs, hCs, hCsb⟩ := hCb ρ hρ
  have hbound : ∀ x, x ≠ 0 → euclideanNorm x < ρ → ‖cliffordCoordinates g₀ x‖ ≤ ∑' k, Cs k := by
    intro x hx0 hxn
    have hxp := hne0 x hx0
    have hxR : x ∈ euclideanAnnulus 0 0 R :=
      ⟨by rw [sub_zero]; exact hxp, by rw [sub_zero]; exact hxn.trans hρ.2⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hsum x hxR
    have hbv : b = 𝔈 (G x) := by
      refine hb.unique ?_
      rw [hGdef, map_sum]
      convert hasSum_sum_of_ne_finset_zero (s := Finset.range (s + 1)) (f := fun k =>
        𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B k) x)))
        (fun k hk => by
          rw [hB0 k (by simp at hk; omega)]; simp) using 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1 x]
      · infer_instance
    have hga : cliffordCoordinates g₀ x = a := by
      rw [hg₀def, cliffordCoordinates_apply, map_add, map_smul, ← cliffordCoordinates_apply f, ← hab, hbv]
      simp
    rw [hga]
    obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul x hx0
    refine ha.norm_le_of_bounded hCs.hasSum fun k => ?_
    have hAk := ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
    have hsc : x = (euclideanNorm x / ρ) • (ρ • 𝔢 ω) := by
      rw [smul_smul, div_mul_cancel₀ _ hρ.1.ne']; exact hω
    rw [hsc, cliffordPolynomialRealize_smul_of_mem_homogeneous hAk, map_smul, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (div_nonneg hxp.le hρ.1.le) k)]
    calc (euclideanNorm x / ρ) ^ k * ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) (ρ • 𝔢 ω))‖
        ≤ 1 * Cs k := mul_le_mul (pow_le_one₀ (div_nonneg hxp.le hρ.1.le) ((div_le_one hρ.1).2 hxn.le))
          (hCsb k ω).1 (norm_nonneg _) zero_le_one
      _ = Cs k := one_mul _
  -- the removable singularity
  have h0 : (0 : EuclideanPoint (n + 1)) ∈ euclideanBall 0 R := by
    show euclideanNorm (0 - 0 : EuclideanPoint (n + 1)) < R
    rw [sub_zero, hnorm0]; exact hR
  obtain ⟨c, hc2, hcD⟩ := exists_update_smoothDirac_eqOn_zero_of_bounded (by omega) (isOpen_euclideanBall 0 R) h0
    (by rw [hBall]; exact hgs.cliffordContDiffOn 2) (by rw [hBall]; exact hgD) hρ.1 hbound
  refine ⟨Function.update g₀ 0 c, hc2, hcD, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by rw [← hBall] at hx; exact hx.2
  rw [Function.update_of_ne hx0, hg₀def, hGdef]
  simp


/-- **The regular part at a pole `a`** [BDS82, 12.3.5, p. 95], `n + 1 ≥ 3`: `exists_regular_part_of_norm_le` about any
point: under `|f(x)| ≤ C |x − a|^{−(n+s)}` on `0 < |x − a| < R`, `f(x) = g(x) + ∑_{k ≤ s} I* B_k (x − a)` with `g`
monogenic on `|x − a| < R`. -/
theorem exists_regular_part_of_norm_le_center (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (a : EuclideanPoint (n + 1)) {R : ℝ}
    (hR : 0 < R) (hf : CliffordContDiffOn 1 f (euclideanAnnulus a 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus a 0 R)) {C : ℝ} (hC0 : 0 ≤ C) {s : ℕ}
    (hbd : ∀ x ∈ euclideanAnnulus a 0 R, ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - a) ^ (n + s))⁻¹) :
    ∃ B : ℕ → CliffordPolynomial (n + 1), (∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 2 g (euclideanBall a R) ∧ EqOn (smoothDirac g) 0 (euclideanBall a R) ∧
        ∀ x ∈ euclideanAnnulus a 0 R,
          f x = g x + ∑ k ∈ Finset.range (s + 1), smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) (x - a) := by
  have hmaps : MapsTo (fun y : EuclideanPoint (n + 1) => y + a) (euclideanAnnulus 0 0 R)
      (euclideanAnnulus a 0 R) := fun y hy => by
    show 0 < euclideanNorm (y + a - a) ∧ euclideanNorm (y + a - a) < R
    rw [add_sub_cancel_right]
    simpa [euclideanAnnulus] using hy
  have hg : CliffordContDiffOn 1 (fun y => f (y + a)) (euclideanAnnulus 0 0 R) := by
    unfold CliffordContDiffOn
    have : cliffordCoordinates (fun y => f (y + a)) = cliffordCoordinates f ∘ fun y => y + a := rfl
    rw [this]
    exact (show ContDiffOn ℝ 1 (cliffordCoordinates f) (euclideanAnnulus a 0 R) from hf).comp
      (contDiff_id.add contDiff_const).contDiffOn hmaps
  have hDg : EqOn (smoothDirac fun y => f (y + a)) 0 (euclideanAnnulus 0 0 R) := fun y hy => by
    rw [smoothDirac_comp_add]; exact hD (hmaps hy)
  obtain ⟨B, hB, g₀, hg₀, hg₀D, hsplit⟩ := exists_regular_part_of_norm_le hn hR hg hDg hC0 (s := s)
    fun y hy => by
      have := hbd _ (hmaps hy)
      rwa [add_sub_cancel_right] at this
  refine ⟨B, hB, fun x => g₀ (x + -a), ?_, fun x hx => ?_, fun x hx => ?_⟩
  · unfold CliffordContDiffOn
    have : cliffordCoordinates (fun x => g₀ (x + -a)) = cliffordCoordinates g₀ ∘ fun x => x + -a := rfl
    rw [this]
    exact (show ContDiffOn ℝ 2 (cliffordCoordinates g₀) (euclideanBall 0 R) from hg₀).comp
      (contDiff_id.add contDiff_const).contDiffOn fun x hx => by
        show euclideanNorm (x + -a - 0) < R
        rw [sub_zero, ← sub_eq_add_neg]; exact hx
  · rw [smoothDirac_comp_add]
    exact hg₀D (show euclideanNorm (x + -a - 0) < R by rw [sub_zero, ← sub_eq_add_neg]; exact hx)
  · have hx' : x - a ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R := by
      show 0 < euclideanNorm (x - a - 0) ∧ euclideanNorm (x - a - 0) < R
      rw [sub_zero]; exact hx
    have := hsplit _ hx'
    rw [sub_add_cancel] at this
    rw [this, sub_eq_add_neg]


theorem SmoothMonogenicAt.comp_sub {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {a x : EuclideanPoint (n + 1)} (hh : SmoothMonogenicAt h (x - a)) :
    SmoothMonogenicAt (fun y => h (y - a)) x := by
  refine ⟨?_, ?_⟩
  · exact ContDiffAt.comp (g := cliffordCoordinates h) x hh.1 (contDiffAt_id.sub contDiffAt_const)
  · rw [show (fun y => h (y - a)) = fun y => h (y + -a) from funext fun y => by rw [sub_eq_add_neg],
      smoothDirac_comp_add, ← sub_eq_add_neg]
    exact hh.2

theorem smoothMonogenicAt_finset_sum {κ : Type*} (t : Finset κ)
    {h : κ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {x : EuclideanPoint (n + 1)}
    (hh : ∀ i ∈ t, SmoothMonogenicAt (h i) x) : SmoothMonogenicAt (fun y => ∑ i ∈ t, h i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using smoothMonogenicAt_zero
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hh j (Finset.mem_insert_self j t)).add (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

/-- **Subtracting the singular parts at finitely many poles leaves an entire function** [BDS82, 12.3.5, p. 95],
`n + 1 ≥ 3`: for `f` monogenic of class `C¹` off finitely many points `a_i`, each a pole,
`|f(x)| ≤ C_i |x − a_i|^{−(n+p_i)}` near `a_i`, `f = g + ∑_i G_i` off the `a_i` with `G_i(x) = ∑_{k ≤ p_i} I* B_{i,k}(x − a_i)`,
`B_{i,k}` homogeneous monogenic, and `g` monogenic on all of `ℝ^{n+1}`. -/
theorem exists_entire_add_singular_parts (hn : 2 ≤ n) {κ : Type*} (s : Finset κ)
    (a : κ → EuclideanPoint (n + 1)) (ha : Set.InjOn a s)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (a '' s)ᶜ) (hD : EqOn (smoothDirac f) 0 (a '' s)ᶜ)
    (hpole : ∀ i ∈ s, ∃ R, 0 < R ∧ ∃ C, 0 ≤ C ∧ ∃ p : ℕ, ∀ x ∈ euclideanAnnulus (a i) 0 R,
      ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - a i) ^ (n + p))⁻¹) :
    ∃ p : κ → ℕ, ∃ B : κ → ℕ → CliffordPolynomial (n + 1),
      (∀ i ∈ s, ∀ k, B i k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), SmoothMonogenicOnNhd g univ ∧
        ∀ x ∉ a '' s, f x = g x + ∑ i ∈ s, ∑ k ∈ Finset.range (p i + 1),
          smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (x - a i) := by
  classical
  have hsn : 2 ≤ n + 1 := by omega
  have hne0 : ∀ x : EuclideanPoint (n + 1), x ≠ 0 → 0 < euclideanNorm x := fun x hx => by
    rw [← norm_euclideanSpaceEquiv_symm]
    exact norm_pos_iff.2 fun h => hx (by simpa using congrArg 𝔢 h)
  have hnorm0 : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by simp [euclideanNorm, euclideanNormSq]
  have hclosed : IsClosed (a '' (s : Set κ)) := (s.finite_toSet.image a).isClosed
  have hfm : SmoothMonogenicOnNhd f (a '' s)ᶜ :=
    smoothMonogenicOnNhd_of_cliffordContDiffOn_one hsn hclosed.isOpen_compl hf hD
  -- a separation radius
  have hsep : ∃ δ, 0 < δ ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ euclideanNorm (a j - a i) := by
    by_cases hD0 : (((s ×ˢ s).filter fun q => q.1 ≠ q.2).image
        fun q => euclideanNorm (a q.2 - a q.1)).Nonempty
    · refine ⟨Finset.min' _ hD0, ?_, fun i hi j hj hij => Finset.min'_le _ _ ?_⟩
      · obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 (Finset.min'_mem _ hD0)
        rw [← hq']
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        exact hne0 _ (sub_ne_zero.2 fun h => hq.2 (ha hq.1.1 hq.1.2 h.symm))
      · exact Finset.mem_image.2 ⟨(i, j), by simp [hi, hj, hij], rfl⟩
    · refine ⟨1, one_pos, fun i hi j hj hij => absurd ⟨euclideanNorm (a j - a i), ?_⟩ hD0⟩
      exact Finset.mem_image.2 ⟨(i, j), by simp [hi, hj, hij], rfl⟩
  obtain ⟨δ, hδ, hδs⟩ := hsep
  -- the local splitting at each pole
  have key : ∀ i ∈ s, ∃ r, 0 < r ∧ (∀ j ∈ s, j ≠ i → r ≤ euclideanNorm (a j - a i)) ∧ ∃ p : ℕ,
      ∃ B : ℕ → CliffordPolynomial (n + 1), (∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 2 g (euclideanBall (a i) r) ∧ EqOn (smoothDirac g) 0 (euclideanBall (a i) r) ∧
        ∀ x ∈ euclideanAnnulus (a i) 0 r,
          f x = g x + ∑ k ∈ Finset.range (p + 1), smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) (x - a i) := by
    intro i hi
    obtain ⟨R, hR, C, hC0, p, hbd⟩ := hpole i hi
    obtain ⟨r, hrdef⟩ : ∃ r, r = min R δ := ⟨_, rfl⟩
    have hr : 0 < r := by rw [hrdef]; exact lt_min hR hδ
    have hrR : r ≤ R := by rw [hrdef]; exact min_le_left _ _
    have hsub : euclideanAnnulus (a i) 0 r ⊆ (a '' s)ᶜ := by
      rintro x hx ⟨j, hj, rfl⟩
      by_cases hji : j = i
      · subst hji; have := hx.1; rw [sub_self, hnorm0] at this; exact lt_irrefl _ this
      · have h1 := hδs i hi j hj (Ne.symm hji)
        have h2 : r ≤ δ := by rw [hrdef]; exact min_le_right _ _
        exact absurd hx.2 (not_lt.2 (h2.trans h1))
    have hann : euclideanAnnulus (a i) 0 r ⊆ euclideanAnnulus (a i) 0 R := fun x hx => ⟨hx.1, hx.2.trans_le hrR⟩
    obtain ⟨B, hB, g, hg, hgD, hsplit⟩ := exists_regular_part_of_norm_le_center hn (a i) hr
      ((show ContDiffOn ℝ 1 (cliffordCoordinates f) _ from hf).mono hsub) (hD.mono hsub) hC0 (s := p)
      fun x hx => hbd x (hann hx)
    exact ⟨r, hr, fun j hj hji => (show r ≤ δ by rw [hrdef]; exact min_le_right _ _).trans
      (hδs i hi j hj (Ne.symm hji)), p, B, hB, g, hg, hgD, hsplit⟩
  choose! r hr hrs p B hB g hg hgD hsplit using key
  obtain ⟨G, hGdef⟩ : ∃ G : κ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      G = fun i x => ∑ k ∈ Finset.range (p i + 1), smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (x - a i) :=
    ⟨_, rfl⟩
  have hGm : ∀ i ∈ s, ∀ x, x ≠ a i → SmoothMonogenicAt (G i) x := fun i hi x hx => by
    rw [hGdef]
    refine smoothMonogenicAt_finset_sum _ fun k _ => SmoothMonogenicAt.comp_sub ?_
    exact ((polynomialMonogenic_realize_smoothMonogenic
      ((mem_homogeneousMonogenicSubmodule _).1 (hB i hi k)).2).smoothMonogenicAt _).smoothInversion
      (sub_ne_zero.2 hx)
  -- the entire function
  obtain ⟨gg, hggdef⟩ : ∃ gg : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), gg = fun x =>
      if hx : ∃ i ∈ s, a i = x then g (Classical.choose hx) x + (-1 : ℝ) • ∑ j ∈ s.erase (Classical.choose hx), G j x
      else f x + (-1 : ℝ) • ∑ j ∈ s, G j x := ⟨_, rfl⟩
  refine ⟨p, B, hB, gg, fun y _ => ?_, fun x hx => ?_⟩
  · by_cases hy : ∃ i ∈ s, a i = y
    · obtain ⟨i, hi, rfl⟩ := hy
      have hball : euclideanBall (a i) (r i) ∈ 𝓝 (a i) := (isOpen_euclideanBall _ _).mem_nhds
        (show euclideanNorm (a i - a i) < r i by rw [sub_self, hnorm0]; exact hr i hi)
      have hgi : SmoothMonogenicOnNhd (g i) (euclideanBall (a i) (r i)) :=
        smoothMonogenicOnNhd_of_cliffordContDiffOn_one hsn (isOpen_euclideanBall _ _)
          ((show ContDiffOn ℝ 2 (cliffordCoordinates (g i)) _ from hg i hi).of_le (by norm_num)) (hgD i hi)
      have hloc : SmoothMonogenicAt (fun x => g i x + (-1 : ℝ) • ∑ j ∈ s.erase i, G j x) (a i) := by
        refine (hgi _ (mem_of_mem_nhds hball)).add
          ((smoothMonogenicAt_finset_sum (h := G) _ fun j hj => hGm j (Finset.mem_of_mem_erase hj) _ ?_).real_smul (-1))
        intro h
        exact Finset.ne_of_mem_erase hj (ha (Finset.mem_of_mem_erase hj) hi h.symm)
      refine hloc.congr_of_eventuallyEq ?_
      filter_upwards [hball] with x hx
      rw [hggdef]
      by_cases hxa : ∃ k ∈ s, a k = x
      · have hk : Classical.choose hxa = i := by
          obtain ⟨hks, hkx⟩ := Classical.choose_spec hxa
          by_contra hne
          have h1 := hrs i hi _ hks hne
          have h2 : euclideanNorm (x - a i) < r i := hx
          rw [hkx] at h1
          linarith
        simp only [hxa, ↓reduceDIte]
        rw [hk]
      · have hxi : x ≠ a i := fun h => hxa ⟨i, hi, h.symm⟩
        have hann : x ∈ euclideanAnnulus (a i) 0 (r i) := ⟨hne0 _ (sub_ne_zero.2 hxi), hx⟩
        simp only [hxa, ↓reduceDIte]
        have hGi : G i x = ∑ k ∈ Finset.range (p i + 1),
            smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (x - a i) := by rw [hGdef]
        rw [hsplit i hi x hann, ← hGi, ← Finset.add_sum_erase s _ hi]
        module
    · have hopen : (a '' s)ᶜ ∈ 𝓝 y := hclosed.isOpen_compl.mem_nhds (by
        rintro ⟨i, hi, rfl⟩; exact hy ⟨i, hi, rfl⟩)
      have hloc : SmoothMonogenicAt (fun x => f x + (-1 : ℝ) • ∑ j ∈ s, G j x) y :=
        (hfm y (mem_of_mem_nhds hopen)).add ((smoothMonogenicAt_finset_sum (h := G) _ fun j hj =>
          hGm j hj y fun h => hy ⟨j, hj, h.symm⟩).real_smul (-1))
      refine hloc.congr_of_eventuallyEq ?_
      filter_upwards [hopen] with x hx
      have hxa : ¬ ∃ k ∈ s, a k = x := fun ⟨k, hk, h⟩ => hx ⟨k, hk, h⟩
      rw [hggdef]
      simp only [hxa, ↓reduceDIte]
  · have hx' : ¬ ∃ i ∈ s, a i = x := fun ⟨i, hi, h⟩ => hx ⟨i, hi, h⟩
    rw [hggdef]
    simp only [hx', ↓reduceDIte]
    have : ∀ i, G i x = ∑ k ∈ Finset.range (p i + 1),
        smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (x - a i) := fun i => by rw [hGdef]
    simp only [← this]
    simp


/-- **Partial fractions** [BDS82, 12.3.5 and 12.3.12, pp. 95, 99], `n + 1 ≥ 3`: a function monogenic off finitely many
poles with a limit `c` at infinity is `c` plus its singular parts, `f(x) = c + ∑_i ∑_{k ≤ p_i} I* B_{i,k}(x − a_i)`. -/
theorem eq_add_singular_parts_of_tendsto (hn : 2 ≤ n) {κ : Type*} (s : Finset κ)
    (a : κ → EuclideanPoint (n + 1)) (ha : Set.InjOn a s)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (a '' s)ᶜ) (hD : EqOn (smoothDirac f) 0 (a '' s)ᶜ)
    (hpole : ∀ i ∈ s, ∃ R, 0 < R ∧ ∃ C, 0 ≤ C ∧ ∃ p : ℕ, ∀ x ∈ euclideanAnnulus (a i) 0 R,
      ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - a i) ^ (n + p))⁻¹)
    {c : EuclideanCliffordCoordinates (n + 1)} (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 c)) :
    ∃ p : κ → ℕ, ∃ B : κ → ℕ → CliffordPolynomial (n + 1),
      (∀ i ∈ s, ∀ k, B i k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        ∀ x ∉ a '' s, f x = (𝔈).symm c + ∑ i ∈ s, ∑ k ∈ Finset.range (p i + 1),
          smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (x - a i) := by
  obtain ⟨p, B, hB, g, hgm, hsplit⟩ := exists_entire_add_singular_parts hn s a ha hf hD hpole
  refine ⟨p, B, hB, fun x hx => ?_⟩
  obtain ⟨hgs, hgD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ).1 hgm
  have hg2 : CliffordContDiff 2 g := by
    have := hgs.cliffordContDiffOn 2
    exact contDiffOn_univ.1 this
  have hgD' : smoothDirac g = 0 := funext fun y => hgD (mem_univ y)
  -- the singular parts vanish at infinity
  have hG : ∀ i ∈ s, Tendsto (fun y => cliffordCoordinates (fun y => ∑ k ∈ Finset.range (p i + 1),
      smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (y - a i)) y) (cocompact _) (𝓝 0) := by
    intro i _
    have hsum : ∀ y, cliffordCoordinates (fun y => ∑ k ∈ Finset.range (p i + 1),
        smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (y - a i)) y =
        ∑ k ∈ Finset.range (p i + 1),
          cliffordCoordinates (smoothInversion (cliffordPolynomialRealize (n + 1) (B i k))) (y - a i) := fun y => by
      simp [cliffordCoordinates_apply, map_sum]
    simp only [hsum]
    rw [show (0 : EuclideanCliffordCoordinates (n + 1)) = ∑ k ∈ Finset.range (p i + 1), 0 by simp]
    refine tendsto_finsetSum _ fun k _ => ?_
    have h1 := tendsto_smoothInversion_cocompact (n := n + 1) (by omega)
      (f := cliffordPolynomialRealize (n + 1) (B i k))
      ((polynomialMonogenic_realize_smoothMonogenic
        ((mem_homogeneousMonogenicSubmodule _).1 (hB i ‹_› k)).2).smoothMonogenicAt 0).1.continuousAt
    exact h1.comp (Homeomorph.subRight (a i)).isClosedEmbedding.tendsto_cocompact
  -- so the entire part tends to `c`
  have hgl : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 c) := by
    have hpoles : (a '' (s : Set κ))ᶜ ∈ cocompact (EuclideanPoint (n + 1)) :=
      (s.finite_toSet.image a).isCompact.compl_mem_cocompact
    have h := hlim.sub (tendsto_finsetSum s hG)
    rw [Finset.sum_const_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hpoles] with y hy
    rw [cliffordCoordinates_apply f, hsplit y hy]
    simp [cliffordCoordinates_apply, map_sum]
  have hconst := eq_const_of_smoothDirac_eq_zero_of_tendsto (by omega) hg2 hgD' hgl
  have hg0 : g = fun _ => g 0 := funext fun y => hconst y 0
  have hc : cliffordCoordinates g 0 = c := by
    have h' : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 (cliffordCoordinates g 0)) := by
      rw [hg0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h' hgl
  rw [hsplit x hx, hconst x 0, ← hc, cliffordCoordinates_apply, LinearEquiv.symm_apply_apply]


/-! ## The residue at a pole of higher order -/

/-- The `p`-th derivative of `s ↦ s^m ψ(s)` tends to `0` at `0` for `p < m`, `ψ` smooth near `0`: by the Leibniz bound
every term carries a positive power of `s`. -/
theorem tendsto_iteratedDeriv_pow_smul_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ψ : ℝ → V} {ρ : ℝ} (hρ : 0 < ρ) (hψ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Ioo (-ρ) ρ)) {m p : ℕ}
    (hmp : p < m) :
    Tendsto (fun t => iteratedDeriv p (fun s => s ^ m • ψ s) t) (𝓝 0) (𝓝 0) := by
  have hU : IsOpen (Ioo (-ρ) ρ) := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hpow : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => s ^ m) (Ioo (-ρ) ρ) :=
    (contDiff_id.pow m).contDiffOn
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ → ℝ, Bd = fun t => ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) *
      (m.descFactorial i * |t| ^ (m - i)) * ‖iteratedFDerivWithin ℝ (p - i) ψ (Ioo (-ρ) ρ) t‖ := ⟨_, rfl⟩
  have hle : ∀ t ∈ Ioo (-ρ) ρ, ‖iteratedDeriv p (fun s => s ^ m • ψ s) t‖ ≤ Bd t := by
    intro t ht
    rw [← iteratedDerivWithin_of_isOpen hU ht, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, hBd]
    refine (norm_iteratedFDerivWithin_smul_le hpow hψ (uniqueDiffOn_Ioo _ _) ht (by exact_mod_cast le_top)).trans
      (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_of_isOpen hU ht,
      iteratedDeriv_pow, norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs]
  have hcont : ContinuousAt Bd 0 := by
    rw [hBd]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine ((continuous_const.mul (continuous_const.mul (continuous_abs.pow _))).continuousAt).mul ?_
    exact ((hψ.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.2 le_top) (uniqueDiffOn_Ioo _ _)).continuousAt
      (hU.mem_nhds h0)).norm
  have hB0 : Bd 0 = 0 := by
    rw [hBd]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [abs_zero, zero_pow (by omega), mul_zero, mul_zero, zero_mul]
  have hT := hcont.tendsto
  rw [hB0] at hT
  refine squeeze_zero_norm' ?_ hT
  filter_upwards [hU.mem_nhds h0] with t ht using hle t ht

/-- The `p`-th derivative of a polynomial `∑_{k ≤ p} s^{p−k} b_k` is `p! b₀`. -/
theorem iteratedDeriv_sum_pow_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (p : ℕ)
    (b : ℕ → V) (t : ℝ) :
    iteratedDeriv p (fun s : ℝ => ∑ k ∈ Finset.range (p + 1), s ^ (p - k) • b k) t =
      (p.factorial : ℝ) • b 0 := by
  have hterm : ∀ k, iteratedDeriv p (fun s : ℝ => s ^ (p - k) • b k) t =
      ((p - k).descFactorial p * t ^ (p - k - p) : ℝ) • b k := fun k => by
    rw [← iteratedDerivWithin_univ, iteratedDerivWithin_smul_const (f := fun s : ℝ => s ^ (p - k))
      (mem_univ t) uniqueDiffOn_univ ((contDiff_id.pow _).contDiffWithinAt) (b k), iteratedDerivWithin_univ,
      iteratedDeriv_pow]
  have hsum : ∀ T : Finset ℕ, iteratedDeriv p (fun s : ℝ => ∑ k ∈ T, s ^ (p - k) • b k) t =
      ∑ k ∈ T, ((p - k).descFactorial p * t ^ (p - k - p) : ℝ) • b k := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      simp only [Finset.sum_insert hj]
      rw [iteratedDeriv_fun_add ((contDiff_id.pow _).smul contDiff_const).contDiffAt
        (ContDiff.contDiffAt (ContDiff.sum fun k _ => (contDiff_id.pow _).smul contDiff_const)), hterm, ih]
  rw [hsum, Finset.sum_eq_single 0]
  · simp [Nat.descFactorial_self]
  · intro k hkr hk
    rw [Finset.mem_range] at hkr
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
    simp
  · simp


/-- **The residue at a pole of order `p + 1`** [BDS82, 12.4.2, p. 101], `n + 1 ≥ 3`: if `|f(x)| ≤ C |x|^{−(n+p)}` on
`0 < |x| < R`, then `f = g + ∑_{k ≤ p} I* B_k` with `g` monogenic on the ball, and along every ray `x = tω`,
`(d/dt)^p [t^{p+n−1} x f(x)] → −p! B₀` as `t → 0+`: `B₀`, and so the residue `−σ(S^n) B₀`
(`ballFluxMul_one_eq_residue`), is a limit of radial derivatives. -/
theorem tendsto_iteratedDeriv_residue (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f (euclideanAnnulus 0 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanAnnulus 0 0 R)) {C : ℝ} (hC0 : 0 ≤ C) {p : ℕ}
    (hbd : ∀ x ∈ euclideanAnnulus 0 0 R, ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm x ^ (n + p))⁻¹) :
    ∃ B : ℕ → CliffordPolynomial (n + 1), (∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 2 g (euclideanBall 0 R) ∧ EqOn (smoothDirac g) 0 (euclideanBall 0 R) ∧
        ∀ x ∈ euclideanAnnulus 0 0 R,
          f x = g x + ∑ k ∈ Finset.range (p + 1), smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) x) ∧
      ∀ ω : unitSphere (n + 1), Tendsto (fun t : ℝ => iteratedDeriv p
        (fun s : ℝ => s ^ (p + n - 1) • 𝔈 (ι (s • 𝔢 ω) * f (s • 𝔢 ω))) t) (𝓝[>] 0)
        (𝓝 (-((p.factorial : ℝ) • 𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0)))) := by
  obtain ⟨B, hB, g, hg2, hgD, hsplit⟩ := exists_regular_part_of_norm_le hn hR hf hD hC0 (s := p) hbd
  refine ⟨B, hB, ⟨g, hg2, hgD, hsplit⟩, fun ω => ?_⟩
  have hsn : 2 ≤ n + 1 := by omega
  have hgs : SmoothMonogenicOnNhd g (euclideanBall 0 R) :=
    smoothMonogenicOnNhd_of_cliffordContDiffOn_one hsn (isOpen_euclideanBall 0 R)
      ((show ContDiffOn ℝ 2 _ _ from hg2).of_le (by norm_num)) hgD
  have hnorm : ∀ s : ℝ, euclideanNorm (s • 𝔢 ω) = |s| := fun s => by
    rw [← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one,
      Real.norm_eq_abs]
  -- the regular part along the ray
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → EuclideanCliffordCoordinates (n + 1),
      ψ = fun s => 𝕄 (𝔈 (ι (𝔢 ω))) (cliffordCoordinates g (s • 𝔢 ω)) := ⟨_, rfl⟩
  have hψ : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Ioo (-R) R) := fun s hs => by
    have hy : s • 𝔢 ω ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R := by
      show euclideanNorm (s • 𝔢 ω - 0) < R
      rw [sub_zero, hnorm]; exact abs_lt.2 hs
    rw [hψdef]
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates g) (s • 𝔢 ω) := (hgs _ hy).1
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => t • 𝔢 ω) s :=
      (contDiff_id.smul (contDiff_const (c := 𝔢 ω))).contDiffAt
    have h3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => 𝕄 (𝔈 (ι (𝔢 ω))) (cliffordCoordinates g (t • 𝔢 ω))) s :=
      contDiffAt_const.clm_apply (ContDiffAt.comp (g := cliffordCoordinates g)
        (f := fun t : ℝ => t • 𝔢 ω) s h1 h2)
    exact h3.contDiffWithinAt
  -- the coefficients of the singular part along the ray
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → EuclideanCliffordCoordinates (n + 1),
      b = fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (B k) (𝔢 ω)) := ⟨_, rfl⟩
  have hb0 : b 0 = 𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0) := by
    rw [hbdef]
    have := cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 (hB 0)).1
      0 (𝔢 ω)
    rw [zero_smul, pow_zero, one_smul] at this
    rw [this]
  -- on `0 < s < R` the function is `s^{p+n} ψ(s) − ∑ s^{p−k} b_k`
  have hray : ∀ s, 0 < s → s < R → s ^ (p + n - 1) • 𝔈 (ι (s • 𝔢 ω) * f (s • 𝔢 ω)) =
      s ^ (p + n) • ψ s - ∑ k ∈ Finset.range (p + 1), s ^ (p - k) • b k := by
    intro s hs hsR
    have hx : s • 𝔢 ω ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R :=
      ⟨by rw [sub_zero, hnorm, abs_of_pos hs]; exact hs, by rw [sub_zero, hnorm, abs_of_pos hs]; exact hsR⟩
    have h1 : euclideanNormSq (𝔢 ω) = 1 := by
      rw [← sq_euclideanNorm, show euclideanNorm (𝔢 ω) = 1 by simpa using hnorm 1, one_pow]
    have hsq : ι (𝔢 ω) * ι (𝔢 ω) = -1 := by
      rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum]
      change algebraMap ℝ _ (-euclideanNormSq (𝔢 ω)) = -1
      rw [h1, map_neg, map_one]
    have hterm : ∀ k ∈ Finset.range (p + 1), s ^ (p + n - 1) •
        𝔈 (ι (s • 𝔢 ω) * smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) (s • 𝔢 ω)) =
        -(s ^ (p - k) • b k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1, hnorm, abs_of_pos hs,
        cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1,
        map_smul]
      have halg : s • ι (𝔢 ω) * ((s ^ (n + 1 + 2 * k))⁻¹ • (s • ι (𝔢 ω) *
          s ^ k • cliffordPolynomialRealize (n + 1) (B k) (𝔢 ω))) =
          (s * (s ^ (n + 1 + 2 * k))⁻¹ * s * s ^ k) •
            (ι (𝔢 ω) * ι (𝔢 ω) * cliffordPolynomialRealize (n + 1) (B k) (𝔢 ω)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        congr 1
        ring
      rw [halg, hsq, neg_one_mul, smul_neg, map_neg, map_smul, smul_neg, smul_smul, hbdef]
      congr 2
      obtain ⟨q, rfl⟩ : ∃ q, p = k + q := ⟨p - k, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [show k + q + (m + 1) - 1 = k + q + m by omega, show k + q - k = q by omega]
      field_simp
      ring
    rw [hsplit _ hx, mul_add, Finset.mul_sum, map_add, map_sum, smul_add, Finset.smul_sum,
      Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    congr 1
    rw [hψdef, map_smul, smul_mul_assoc, map_smul, smul_smul, ← cliffordMulCoord_apply]
    simp only [cliffordCoordinates_apply]
    congr 1
    rw [← pow_succ, show p + n - 1 + 1 = p + n by omega]
  -- the limit
  have hev : ∀ t ∈ Ioo 0 R, iteratedDeriv p (fun s : ℝ => s ^ (p + n - 1) • 𝔈 (ι (s • 𝔢 ω) * f (s • 𝔢 ω))) t =
      iteratedDeriv p (fun s => s ^ (p + n) • ψ s) t - (p.factorial : ℝ) • b 0 := by
    intro t ht
    rw [Filter.EventuallyEq.iteratedDeriv_eq p (f := fun s : ℝ => s ^ (p + n - 1) • 𝔈 (ι (s • 𝔢 ω) * f (s • 𝔢 ω)))
      (g := fun s => s ^ (p + n) • ψ s - ∑ k ∈ Finset.range (p + 1), s ^ (p - k) • b k)
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hray s hs.1 hs.2)]
    have hc1 : ContDiffAt ℝ p (fun s : ℝ => s ^ (p + n) • ψ s) t :=
      ((contDiff_id.pow _).contDiffAt.smul ((hψ.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by linarith [ht.1], ht.2⟩)))).of_le (by exact_mod_cast le_top)
    have hc2 : ContDiffAt ℝ p (fun s : ℝ => ∑ k ∈ Finset.range (p + 1), s ^ (p - k) • b k) t :=
      (ContDiff.sum fun k _ => (contDiff_id.pow _).smul contDiff_const).contDiffAt
    rw [iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_sum_pow_smul]
  have hlim := ((tendsto_iteratedDeriv_pow_smul_zero hR hψ (m := p + n) (p := p) (by omega)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).sub_const ((p.factorial : ℝ) • b 0)
  rw [zero_sub] at hlim
  rw [← hb0]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  exact (hev t ht).symm



/-! ## The removable singularity at infinity -/

/-- **A bounded monogenic function outside a ball has a limit at infinity** [BDS82, 12.3.9, p. 98, carried to `∞` by
the inversion of DSS92, II.1.9], `n + 1 ≥ 3`: for `f` monogenic of class `C¹` on `|x| > R` with `|f| ≤ M` there,
`f(x) → c` as `x → ∞`. The inversion `I* f` is `O(|y|^{−n})` near `0`, a pole of order at most one; with its
regular part `g`, `f = B₀ − I* g`, and `I* g → 0`. -/
theorem exists_tendsto_cocompact_of_norm_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {R : ℝ} (hR : 0 < R)
    (hf : CliffordContDiffOn 1 f {x | R < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | R < euclideanNorm x}) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, R < euclideanNorm x → ‖cliffordCoordinates f x‖ ≤ M) :
    ∃ c : EuclideanCliffordCoordinates (n + 1), Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 c) := by
  have hsn : 2 ≤ n + 1 := by omega
  have hU : IsOpen {x : EuclideanPoint (n + 1) | R < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hfm := smoothMonogenicOnNhd_of_cliffordContDiffOn_one hsn hU hf hD
  have hnorm0 : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by simp [euclideanNorm, euclideanNormSq]
  have hpos : ∀ x : EuclideanPoint (n + 1), x ≠ 0 → 0 < euclideanNorm x := fun x hx => by
    rw [← norm_euclideanSpaceEquiv_symm]
    exact norm_pos_iff.2 fun h => hx (by simpa using congrArg 𝔢 h)
  have hninv : ∀ x : EuclideanPoint (n + 1), x ≠ 0 → euclideanNorm (inversionMap x) = (euclideanNorm x)⁻¹ :=
    fun x hx => by
      rw [euclideanNorm, euclideanNormSq_inversionMap, euclideanNorm, Real.sqrt_inv]
  -- the inversion has at most a simple pole at `0`
  have hann : ∀ y ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R⁻¹,
      y ≠ 0 ∧ R < euclideanNorm (inversionMap y) := fun y hy => by
    have h1 : 0 < euclideanNorm y := by simpa using hy.1
    have hy0 : y ≠ 0 := fun h => by rw [h, hnorm0] at h1; exact lt_irrefl _ h1
    refine ⟨hy0, ?_⟩
    rw [hninv y hy0]
    have h2 : euclideanNorm y < R⁻¹ := by simpa using hy.2
    exact (lt_inv_comm₀ h1 hR).1 h2
  have hFm : SmoothMonogenicOnNhd (smoothInversion f) (euclideanAnnulus 0 0 R⁻¹) := fun y hy =>
    hfm.smoothInversion y ⟨(hann y hy).1, (hann y hy).2⟩
  obtain ⟨hFs, hFD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_euclideanAnnulus 0 0 R⁻¹)).1 hFm
  obtain ⟨C, hC0, hC⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le (n + 1)
  have hbd : ∀ y ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R⁻¹,
      ‖cliffordCoordinates (smoothInversion f) y‖ ≤ (‖𝕄‖ * C * M) * (euclideanNorm y ^ (n + 0))⁻¹ := by
    intro y hy
    obtain ⟨hy0, hyR⟩ := hann y hy
    have hK := hC y
    rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring, Real.rpow_neg (hpos y hy0).le,
      Real.rpow_natCast] at hK
    rw [cliffordCoordinates_apply, smoothInversion, ← cliffordMulCoord_apply, add_zero]
    calc ‖𝕄 (𝔈 (cauchyKernel (n + 1) y)) (𝔈 (f (inversionMap y)))‖
        ≤ ‖𝕄‖ * ‖𝔈 (cauchyKernel (n + 1) y)‖ * ‖𝔈 (f (inversionMap y))‖ := (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * (C * (euclideanNorm y ^ n)⁻¹) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK (𝕄).opNorm_nonneg) (hM _ hyR) (norm_nonneg _)
            (mul_nonneg (𝕄).opNorm_nonneg (mul_nonneg hC0 (inv_nonneg.2 (pow_nonneg (euclideanNorm_nonneg _) _))))
      _ = _ := by ring
  obtain ⟨B, hB, g, hg2, hgD, hsplit⟩ := exists_regular_part_of_norm_le hn (inv_pos.2 hR)
    (hFs.cliffordContDiffOn 1) hFD (mul_nonneg (mul_nonneg (𝕄).opNorm_nonneg hC0) hM0) (s := 0) hbd
  -- invert back: `f = B₀ − I* g`
  have hB0c : ∀ x, cliffordPolynomialRealize (n + 1) (B 0) x = cliffordPolynomialRealize (n + 1) (B 0) 0 :=
    fun x => by
      have := cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 (hB 0)).1
        0 x
      rw [zero_smul, pow_zero, one_smul] at this
      exact this.symm
  have hfx : ∀ x, R < euclideanNorm x →
      cliffordCoordinates f x = 𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0) - cliffordCoordinates (smoothInversion g) x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => by rw [h, hnorm0] at hx; linarith
    have hyann : inversionMap x ∈ euclideanAnnulus (0 : EuclideanPoint (n + 1)) 0 R⁻¹ := by
      refine ⟨?_, ?_⟩
      · rw [sub_zero, hninv x hx0]; exact inv_pos.2 (hpos x hx0)
      · rw [sub_zero, hninv x hx0]; exact inv_strictAnti₀ hR hx
    have h1 := smoothInversion_smoothInversion (f := f) hx0
    have h2 : smoothInversion (smoothInversion f) x = smoothInversion g x +
        smoothInversion (smoothInversion (cliffordPolynomialRealize (n + 1) (B 0))) x := by
      change cauchyKernel (n + 1) x * smoothInversion f (inversionMap x) =
        cauchyKernel (n + 1) x * g (inversionMap x) +
          cauchyKernel (n + 1) x * smoothInversion (cliffordPolynomialRealize (n + 1) (B 0)) (inversionMap x)
      rw [hsplit _ hyann, Finset.sum_range_one, mul_add]
    rw [smoothInversion_smoothInversion (f := cliffordPolynomialRealize (n + 1) (B 0)) hx0, hB0c, h1] at h2
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, ← map_sub]
    congr 1
    rw [← neg_neg (f x), h2]
    abel
  -- `I* g → 0`
  have hg0 : ContinuousAt (cliffordCoordinates g) 0 :=
    ((show ContDiffOn ℝ 2 _ _ from hg2).continuousOn).continuousAt
      ((isOpen_euclideanBall 0 R⁻¹).mem_nhds (show euclideanNorm (0 - 0 : EuclideanPoint (n + 1)) < R⁻¹ by
        rw [sub_zero, hnorm0]; exact inv_pos.2 hR))
  have hIg := tendsto_smoothInversion_cocompact (n := n + 1) hsn hg0
  refine ⟨𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0), ?_⟩
  have h := (tendsto_const_nhds (x := 𝔈 (cliffordPolynomialRealize (n + 1) (B 0) 0))).sub hIg
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(isCompact_euclideanClosedBall (0 : EuclideanPoint (n + 1)) R).compl_mem_cocompact] with x hx
  have hxR : R < euclideanNorm x := by
    have : ¬ euclideanNorm (x - 0) ≤ R := hx
    rw [sub_zero] at this
    exact lt_of_not_ge this
  exact (hfx x hxR).symm


/-- **Monogenic functions on the extended space with finitely many poles** [BDS82, 12.3.5 and 12.3.9], `n + 1 ≥ 3`:
a function monogenic off finitely many poles and bounded outside a ball is a constant plus its singular parts — the
Clifford analogue of the partial fraction decomposition of a rational function. -/
theorem eq_add_singular_parts_of_norm_le (hn : 2 ≤ n) {κ : Type*} (s : Finset κ)
    (a : κ → EuclideanPoint (n + 1)) (ha : Set.InjOn a s)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (a '' s)ᶜ) (hD : EqOn (smoothDirac f) 0 (a '' s)ᶜ)
    (hpole : ∀ i ∈ s, ∃ R, 0 < R ∧ ∃ C, 0 ≤ C ∧ ∃ p : ℕ, ∀ x ∈ euclideanAnnulus (a i) 0 R,
      ‖cliffordCoordinates f x‖ ≤ C * (euclideanNorm (x - a i) ^ (n + p))⁻¹)
    {R M : ℝ} (hR : 0 < R) (haR : ∀ i ∈ s, euclideanNorm (a i) ≤ R) (hM0 : 0 ≤ M)
    (hM : ∀ x, R < euclideanNorm x → ‖cliffordCoordinates f x‖ ≤ M) :
    ∃ c : EuclideanCliffordCoordinates (n + 1), ∃ p : κ → ℕ, ∃ B : κ → ℕ → CliffordPolynomial (n + 1),
      (∀ i ∈ s, ∀ k, B i k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        ∀ x ∉ a '' s, f x = (𝔈).symm c + ∑ i ∈ s, ∑ k ∈ Finset.range (p i + 1),
          smoothInversion (cliffordPolynomialRealize (n + 1) (B i k)) (x - a i) := by
  have hsub : {x : EuclideanPoint (n + 1) | R < euclideanNorm x} ⊆ (a '' s)ᶜ := by
    rintro x hx ⟨i, hi, rfl⟩
    exact absurd (haR i hi) (not_le.2 hx)
  obtain ⟨c, hc⟩ := exists_tendsto_cocompact_of_norm_le hn hR
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) _ from hf).mono hsub) (hD.mono hsub) hM0 hM
  exact ⟨c, eq_add_singular_parts_of_tendsto hn s a ha hf hD hpole hc⟩

end CliffordAnalysis
