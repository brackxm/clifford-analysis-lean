/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
public import CliffordAnalysis.Axial.AppellPlaneWave
public import CliffordAnalysis.CKSmooth.GeneralizedCKAxisSeries

/-!
# The plane wave decomposition of the generalized CK extension

[DDG23, Theorem 5.2, pp. 15–16], for power series. The slice extension of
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
`t₀`, and the identity is Corollary 5.4 summed. For `f₀` analytic at `t₀` the source's exponential
form follows (`smul_generalizedCKAnalytic_eq_integral_tsum_iteratedDeriv`): about `x₀` near `t₀`
the power series of `f₀` has radius beyond `|x|` (`HasFPowerSeriesOnBall.changeOrigin`), its
coefficients are `f₀⁽ʲ⁾(x₀)/j!`, and its slice extension at `x₀ + ⟨x, ω⟩ ω` is
`∑ⱼ (⟨x, ω⟩ ω)ʲ f₀⁽ʲ⁾(x₀)/j! = exp(⟨ω, x⟩ ω ∂_{x₀}) f₀(x₀)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

open scoped Nat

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

/-! ## Real-analytic data: the exponential form -/

/-- A power series on `|s − t| < r` in coordinates: below every real `R` with `R ≤ r`, its Clifford
coefficients are absolutely summable and it is `∑ₖ (s − t)ᵏ cₖ`. -/
theorem powSeries_of_hasFPowerSeriesOnBall {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {P : FormalMultilinearSeries ℝ ℝ (EuclideanCliffordCoordinates n)} {t : ℝ} {r : ENNReal}
    (hP : HasFPowerSeriesOnBall f₀ P t r) {R : ℝ} (hR : 0 < R) (hRr : ENNReal.ofReal R ≤ r) :
    (∀ r', 0 ≤ r' → r' < R → Summable fun k => ‖𝔈 ((𝔈).symm (P.coeff k))‖ * r' ^ k) ∧
      ∀ s, |s - t| < R → f₀ s = ∑' k, (s - t) ^ k • 𝔈 ((𝔈).symm (P.coeff k)) := by
  refine ⟨fun r' hr' hr'R => ?_, fun s hs => ?_⟩
  · have hlt : ((r'.toNNReal : NNReal) : ENNReal) < P.radius := by
      rw [ENNReal.ofNNReal_toNNReal]
      exact ((ENNReal.ofReal_lt_ofReal_iff hR).2 hr'R).trans_le (hRr.trans hP.r_le)
    have := P.summable_norm_mul_pow hlt
    simpa [← FormalMultilinearSeries.norm_apply_eq_norm_coef, Real.coe_toNNReal _ hr'] using this
  · have hy : s - t ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hRr
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hs
    have h := hP.hasSum hy
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, add_sub_cancel] at h
    simpa using h.tsum_eq.symm

/-- **The plane wave decomposition of the generalized CK extension, in the exponential form**
[DDG23, Theorem 5.2, p. 15, the first equality], `n ≥ 1`: for `f₀` analytic at `t₀`, near `(t₀, 0)`,
`σ(S^{n−1}) GCK[f₀](x₀, x) = ∫_{S^{n−1}} exp(⟨ω, x⟩ ω ∂_{x₀}) f₀(x₀) dσ(ω)`, the exponential being
the Taylor series `∑ⱼ (⟨x, ω⟩ ω)ʲ f₀⁽ʲ⁾(x₀)/j!` about `x₀`. It is `integral_sliceSeries_planeWave`
for the power series of `f₀` about `x₀`, whose radius exceeds `|x|` on `|x₀ − t₀| + |x| < ε`. -/
theorem smul_generalizedCKAnalytic_eq_integral_tsum_iteratedDeriv (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ} (hf : AnalyticAt ℝ f₀ t₀) :
    ∃ ε > 0, ∀ p : ℝ × EuclideanPoint n, |p.1 - t₀| + euclideanNorm p.2 < ε →
      (sphereMeasure n).real Set.univ • 𝔈 (generalizedCKAnalytic f₀ p) =
        ∫ ω, ∑' j : ℕ, ((j ! : ℝ)⁻¹) • 𝔈
          (((p.2 ⬝ᵥ spherePoint ω) • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω)) ^ j *
            (𝔈).symm (iteratedDeriv j f₀ p.1)) ∂sphereMeasure n := by
  obtain ⟨P, r, hP⟩ := hf
  obtain ⟨R, -, hR1, hRr⟩ := ENNReal.lt_iff_exists_real_btwn.1 hP.r_pos
  have hR : 0 < R := ENNReal.ofReal_pos.1 hR1
  refine ⟨R, hR, fun p hp => ?_⟩
  set y := p.1 - t₀
  have hy0 : |y| < R := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp
  have hy : (‖y‖₊ : ENNReal) < r := by
    refine lt_of_le_of_lt ?_ hRr
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal hy0.le
  have hP' := hP.changeOrigin hy
  rw [show t₀ + y = p.1 by ring] at hP'
  set R' := R - |y|
  have hR' : 0 < R' := by simp only [R']; linarith
  have hR'r : ENNReal.ofReal R' ≤ r - ‖y‖₊ := by
    rw [ENNReal.le_sub_iff_add_le_right ENNReal.coe_ne_top hy.le, ← ENNReal.ofReal_coe_nnreal,
      coe_nnnorm, Real.norm_eq_abs, ← ENNReal.ofReal_add hR'.le (abs_nonneg _),
      show R' + |y| = R by simp only [R']; ring]
    exact hRr.le
  obtain ⟨hc, hfc⟩ := powSeries_of_hasFPowerSeriesOnBall hP' hR' hR'r
  set c : ℕ → EuclideanCliffordAlgebra n := fun k => (𝔈).symm ((P.changeOrigin y).coeff k)
  have hq : |p.1 - p.1| + euclideanNorm p.2 < R' := by
    rw [sub_self, abs_zero, zero_add]; simp only [R']; linarith
  rw [← generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc hq,
    ← integral_sliceSeries_planeWave hn p.1 hc hq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [sliceSeries, LinearEquiv.apply_symm_apply]
  refine tsum_congr fun j => ?_
  have hpw : planeWavePoint p ω - algebraMap ℝ (EuclideanCliffordAlgebra n) p.1 =
      (p.2 ⬝ᵥ spherePoint ω) • CliffordAlgebra.ι (euclideanQuadraticForm n) (spherePoint ω) := by
    simp [planeWavePoint]
  -- the coefficients are the Taylor coefficients at `x₀`
  have hI : IsOpen {s : ℝ | |s - p.1| < R'} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : f₀ =ᶠ[𝓝 p.1] fun s => ∑' k, (s - p.1) ^ k • 𝔈 (c k) := by
    filter_upwards [hI.mem_nhds (by simpa using hR')] with s hs
    exact hfc s hs
  have hd : iteratedDeriv j f₀ p.1 = (j ! : ℝ) • 𝔈 (c j) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, (hev.iteratedFDeriv ℝ j).eq_of_nhds,
      ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_powSeries hc j (by simpa using hR'),
      powDerivSeries, tsum_eq_single 0]
    · simp [Nat.descFactorial_self, c]
    · intro a ha
      simp [zero_pow ha]
  rw [hpw, hd, map_smul, LinearEquiv.symm_apply_apply, mul_smul_comm, map_smul, smul_smul,
    inv_mul_cancel₀ (by positivity : (j ! : ℝ) ≠ 0), one_smul]

end CliffordAnalysis
