/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
import CliffordAnalysis.Axial.AppellPlaneWave

/-!
# The plane wave decomposition of the generalized CK extension

[DDG23, Theorem 5.2, pp. 14–15], for power series. The slice extension of
`f₀(x₀) = ∑ₖ (x₀ − t₀)ᵏ cₖ` to a paravector `q` is `f(q) = ∑ₖ (q − t₀)ᵏ cₖ` (`sliceSeries`), and its
generalized CK extension is the mean of `f` over the plane waves `x₀ + ⟨x, ω⟩ ω`:

`σ(S^{n−1}) GCK[f₀](x₀, x) = ∫_{S^{n−1}} f(x₀ + ⟨x, ω⟩ ω) dσ(ω)`
(`integral_sliceSeries_planeWave`),

for `n ≥ 1` and `|x₀ − t₀| + |x| < R` when `∑ₖ |cₖ| rᵏ < ∞` for `r < R`. Termwise this is
[DDG23, Corollary 5.4] (`integral_planeWave_pow_eq_ckAppellPolynomial`); the series of integrals is
dominated by `σ K ∑ₖ (|x₀ − t₀| + |x|)ᵏ |cₖ|`, since `|(u + λω)ᵏ c| ≤ K (|u| + |λ|)ᵏ |c|` and
`|⟨x, ω⟩| ≤ |x|` (`norm_planeWave_pow_mul_le`).

The source proves the identity for any real-analytic `f₀` through the plane wave extension
`exp(⟨ω, x⟩ ω ∂_{x₀}) f₀` and the Funk–Hecke formulas; here `f₀` is given by its power series about
`t₀`, and the identity is Corollary 5.4 summed.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The slice extension** of `∑ₖ (x₀ − t₀)ᵏ cₖ` to a Clifford number `q`: `∑ₖ (q − t₀)ᵏ cₖ`,
summed in coordinates. -/
def sliceSeries (t₀ : ℝ) (c : ℕ → EuclideanCliffordAlgebra n) (q : EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' k, 𝔈 ((q - algebraMap ℝ (EuclideanCliffordAlgebra n) t₀) ^ k * c k))

/-- The plane wave `x₀ + ⟨x, ω⟩ ω`. -/
def planeWavePoint (p : ℝ × EuclideanPoint n) (ω : unitSphere n) : EuclideanCliffordAlgebra n :=
  algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 +
    (p.2 ⬝ᵥ spherePoint ω) • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)

theorem abs_dotProduct_spherePoint_le (x : EuclideanPoint n) (ω : unitSphere n) :
    |x ⬝ᵥ spherePoint ω| ≤ euclideanNorm x := by
  have h := abs_real_inner_le_norm ((euclideanSpaceEquiv n).symm x) (ω : EuclideanSpace ℝ (Fin n))
  rw [inner_eq_dotProduct_spherePoint] at h
  simpa [norm_euclideanSpaceEquiv_symm, mem_sphere_zero_iff_norm.1 ω.2] using h

theorem euclideanNorm_spherePoint (ω : unitSphere n) : euclideanNorm (spherePoint ω) = 1 := by
  rw [euclideanNorm, euclideanNormSq, ← Real.sqrt_one]
  congr 1
  rw [← spherePoint_dotProduct_self ω]
  simp [dotProduct, sq]

/-- `ω ↦ ωᵇ c` is continuous on the sphere, in coordinates. -/
theorem continuous_ι_spherePoint_pow_mul (c : EuclideanCliffordAlgebra n) (b : ℕ) :
    Continuous fun ω : unitSphere n =>
      𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω) ^ b * c) := by
  have hL : Continuous fun ω : unitSphere n =>
      𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω) * c) :=
    (LinearMap.continuous_of_finiteDimensional ((𝔈).toLinearMap ∘ₗ LinearMap.mulRight ℝ c ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm n))).comp continuous_spherePoint
  simp_rw [ι_pow_eq_parity, spherePoint_dotProduct_self, smul_mul_assoc, map_smul]
  by_cases hb : Even b
  · simp only [hb, ite_true, one_mul]
    exact continuous_const
  · simp only [hb, ite_false]
    exact hL.const_smul ((-1 : ℝ) ^ (b / 2))

/-- `ω ↦ (u + ⟨x, ω⟩ ω)ᵏ c` is continuous on the sphere, in coordinates. -/
theorem continuous_planeWave_pow_mul (u : ℝ) (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n)
    (k : ℕ) :
    Continuous fun ω : unitSphere n => 𝔈 ((algebraMap ℝ (EuclideanCliffordAlgebra n) u +
      (x ⬝ᵥ spherePoint ω) • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)) ^ k *
        c) := by
  simp_rw [planeWave_pow_eq_sum, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul]
  exact continuous_finsetSum _ fun b _ =>
    (continuous_const.mul ((continuous_dotProduct_spherePoint x).pow b)).smul
      (continuous_ι_spherePoint_pow_mul c b)

/-- **`|(u + λω)ᵏ c| ≤ K (|u| + |λ|)ᵏ |c|`** in coordinates, `ω` a unit vector. -/
theorem norm_planeWave_pow_mul_le {K : ℝ} (hK : 1 ≤ K)
    (hKx : ∀ (x : EuclideanPoint n) (c : EuclideanCliffordAlgebra n),
      ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) x * c)‖ ≤ K * euclideanNorm x * ‖𝔈 c‖)
    (u lam : ℝ) (ω : unitSphere n) (c : EuclideanCliffordAlgebra n) (k : ℕ) :
    ‖𝔈 ((algebraMap ℝ (EuclideanCliffordAlgebra n) u +
        lam • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)) ^ k * c)‖ ≤
      K * (|u| + |lam|) ^ k * ‖𝔈 c‖ := by
  rw [planeWave_pow_eq_sum, Finset.sum_mul, map_sum, add_comm |u|, add_pow, Finset.mul_sum,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  rw [smul_mul_assoc, map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
    Nat.abs_cast]
  have h1 := norm_ι_pow_mul_le hK hKx (spherePoint ω) c b
  rw [euclideanNorm_spherePoint, one_pow, mul_one] at h1
  calc (k.choose b : ℝ) * |u| ^ (k - b) * |lam| ^ b *
        ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω) ^ b * c)‖
      ≤ (k.choose b : ℝ) * |u| ^ (k - b) * |lam| ^ b * (K * ‖𝔈 c‖) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

/-- **The plane wave decomposition of the generalized CK extension** [DDG23, Theorem 5.2,
pp. 14–15], `n ≥ 1`: for `∑ₖ |cₖ| rᵏ < ∞` whenever `r < R` and `|x₀ − t₀| + |x| < R`,
`∫_{S^{n−1}} f(x₀ + ⟨x, ω⟩ ω) dσ(ω) = σ(S^{n−1}) GCK[f₀](x₀, x)` in coordinates, `f` the slice
extension of `f₀ = ∑ₖ (x₀ − t₀)ᵏ cₖ`. -/
theorem integral_sliceSeries_planeWave (hn : n ≠ 0) (t₀ : ℝ) {R : ℝ}
    {c : ℕ → EuclideanCliffordAlgebra n}
    (hc : ∀ r, 0 ≤ r → r < R → Summable fun k => ‖𝔈 (c k)‖ * r ^ k) {p : ℝ × EuclideanPoint n}
    (hp : |p.1 - t₀| + euclideanNorm p.2 < R) :
    ∫ ω, 𝔈 (sliceSeries t₀ c (planeWavePoint p ω)) ∂sphereMeasure n =
      (sphereMeasure n).real Set.univ • 𝔈 (generalizedCKSeries t₀ c p) := by
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set u := p.1 - t₀
  set ρ := |u| + euclideanNorm p.2
  have hρ0 : 0 ≤ ρ := add_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)
  set W : unitSphere n → EuclideanCliffordAlgebra n := fun ω =>
    algebraMap ℝ (EuclideanCliffordAlgebra n) u +
      (p.2 ⬝ᵥ spherePoint ω) • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)
  set F : ℕ → unitSphere n → EuclideanCliffordCoordinates n := fun k ω => 𝔈 (W ω ^ k * c k)
  have hpw : ∀ ω, planeWavePoint p ω - algebraMap ℝ (EuclideanCliffordAlgebra n) t₀ = W ω := by
    intro ω
    simp only [planeWavePoint, W, u, map_sub]
    abel
  have hFb : ∀ k ω, ‖F k ω‖ ≤ K * ρ ^ k * ‖𝔈 (c k)‖ := by
    intro k ω
    refine (norm_planeWave_pow_mul_le hK hKx u _ ω (c k) k).trans ?_
    have : |u| + |p.2 ⬝ᵥ spherePoint ω| ≤ ρ :=
      add_le_add (le_refl _) (abs_dotProduct_spherePoint_le p.2 ω)
    gcongr
  have hsum : Summable fun k => ‖𝔈 (c k)‖ * ρ ^ k := hc ρ hρ0 hp
  have hint : ∀ k, Integrable (F k) (sphereMeasure n) := fun k =>
    integrable_sphereMeasure_of_continuous (continuous_planeWave_pow_mul u p.2 (c k) k)
  have hnorm : Summable fun k => ∫ ω, ‖F k ω‖ ∂sphereMeasure n := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      ((hsum.mul_left (K * (sphereMeasure n).real Set.univ)))
    calc ∫ ω, ‖F k ω‖ ∂sphereMeasure n ≤ ∫ _ω, K * ρ ^ k * ‖𝔈 (c k)‖ ∂sphereMeasure n :=
          integral_mono (hint k).norm (integrable_const _) fun ω => hFb k ω
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  -- termwise: Corollary 5.4
  have hterm : ∀ k, ∫ ω, F k ω ∂sphereMeasure n =
      (sphereMeasure n).real Set.univ • 𝔈 (generalizedCKTerm t₀ (c k) k p) := by
    intro k
    have h := integral_planeWave_pow_eq_ckAppellPolynomial hn k (u, p.2)
    have hG : Integrable (fun ω => 𝔈 (W ω ^ k)) (sphereMeasure n) := by
      refine integrable_sphereMeasure_of_continuous ?_
      simpa [W] using continuous_planeWave_pow_mul u p.2 1 k
    have hR' := (cliffordCoordinateMulRight (n := n) (c k)).integral_comp_comm hG
    have hFR : ∀ ω, F k ω = cliffordCoordinateMulRight (c k) (𝔈 (W ω ^ k)) := fun ω => by
      rw [cliffordCoordinateMulRight_apply, LinearEquiv.symm_apply_apply]
    simp only [hFR]
    rw [hR']
    simp only [W] at h ⊢
    rw [h, map_smul, cliffordCoordinateMulRight_apply, LinearEquiv.symm_apply_apply,
        generalizedCKTerm]
  calc ∫ ω, 𝔈 (sliceSeries t₀ c (planeWavePoint p ω)) ∂sphereMeasure n
      = ∫ ω, ∑' k, F k ω ∂sphereMeasure n := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [sliceSeries, LinearEquiv.apply_symm_apply, hpw, F]
    _ = ∑' k, ∫ ω, F k ω ∂sphereMeasure n :=
        (integral_tsum_of_summable_integral_norm hint hnorm).symm
    _ = _ := by
        simp only [hterm, generalizedCKSeries, LinearEquiv.apply_symm_apply]
        exact tsum_const_smul'' _

end CliffordAnalysis
