/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HarmonicOscillator


/-!
# The heat semigroup of a nonnegative diagonal operator

For an internal Hilbert sum `E = ⨁̂ₖ Vₖ` and real `μₖ ≥ c ≥ 0`, the diagonal operator
`T x = ∑ₖ μₖ Pₖ x` of `ClassicalAnalysis/DiagonalOperator.lean` generates the semigroup
`e^{−tT} x = ∑ₖ e^{−tμₖ} Pₖ x`, the functional calculus of `ClassicalAnalysis/DiagonalFunctionalCalculus.lean`
at `λ ↦ e^{−t max(λ, c)}` (`diagonalHeatMultiplier`):

* `tendsto_diagonalCalc_diagonalHeatMultiplier` — **`e^{−tT}` is strongly continuous**,
  `e^{−tT} x → x` as `t → 0⁺`;
* `tendsto_diagonalCalc_diagonalHeatMultiplier_sub_div`, `mem_graph_diagonalOperator_of_tendsto` —
  **its generator is exactly `−T`**: `(e^{−tT} x − x)/t → −T x` on the domain of `T`, and a limit
  `y` of `(e^{−tT} x − x)/t` forces `x` into the domain with `T x = −y`;
* `mem_graph_diagonalCalc_diagonalHeatMultiplier`, `norm_diagonalCalc_diagonalSmoothingMultiplier_le`
  — **`e^{−tT}` is smoothing**: for `t > 0` it maps `E` into the domain of `T`, with
  `‖T e^{−tT} x‖ ≤ (e t)⁻¹ ‖x‖`.

The harmonic oscillator of `ClassicalAnalysis/Gaussian/HarmonicOscillator.lean` is the case `c = 1`; the
Ornstein–Uhlenbeck operator and the Clifford–Hermite oscillator are the cases `c = 0` and `c = n`
(`ClassicalAnalysis/Gaussian/OrnsteinUhlenbeckGenerator.lean`, `Ball/CliffordHermiteGenerator.lean`).

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ClassicalAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {V : ι → Submodule ℝ E} [∀ k, (V k).HasOrthogonalProjection]
  (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) {μ : ι → ℝ} {c : ℝ}

/-- The heat multiplier `λ ↦ e^{−t max(λ, c)}`. -/
def diagonalHeatMultiplier (c t lam : ℝ) : ℝ := Real.exp (-(t * max lam c))

/-- The heat multiplier is positive. -/
theorem diagonalHeatMultiplier_pos (c t lam : ℝ) : 0 < diagonalHeatMultiplier c t lam := Real.exp_pos _

/-- `|e^{−t max(λ, c)}| ≤ 1` for `c, t ≥ 0`. -/
theorem abs_diagonalHeatMultiplier_le (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    |diagonalHeatMultiplier c t lam| ≤ 1 := by
  rw [diagonalHeatMultiplier, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg ht (hc.trans (le_max_right _ _))

include hH in
/-- **The diagonal heat semigroup is strongly continuous**: for `0 ≤ c`,
`e^{−t max(T, c)} x → x` as `t → 0⁺`. -/
theorem tendsto_diagonalCalc_diagonalHeatMultiplier (hc : 0 ≤ c) (x : E) :
    Tendsto (fun t => diagonalCalc V μ (diagonalHeatMultiplier c t) x) (𝓝[≥] 0) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ t, 0 ≤ t → ‖diagonalCalc V μ (diagonalHeatMultiplier c t) x - x‖ ^ 2 =
      ∑' k, (diagonalHeatMultiplier c t (μ k) - 1) ^ 2 * ‖(V k).starProjection x‖ ^ 2 := fun t ht => by
    refine ((hasSum_norm_sq_starProjection_of_isHilbertSum hH
      (diagonalCalc V μ (diagonalHeatMultiplier c t) x - x)).congr_fun fun k => ?_).tsum_eq.symm
    rw [map_sub, starProjection_diagonalCalc hH _ (abs_diagonalHeatMultiplier_le hc ht),
      show ∀ (a : ℝ) (v : E), a • v - v = (a - 1) • v from fun a v => by rw [sub_smul, one_smul],
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hlim : Tendsto (fun t => ∑' k, (diagonalHeatMultiplier c t (μ k) - 1) ^ 2 *
      ‖(V k).starProjection x‖ ^ 2) (𝓝[≥] 0) (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖(V k).starProjection x‖ ^ 2)
      (hasSum_norm_sq_starProjection_of_isHilbertSum hH x).summable (fun k => ?_) ?_
    · have hcont : Continuous fun t => (diagonalHeatMultiplier c t (μ k) - 1) ^ 2 *
          ‖(V k).starProjection x‖ ^ 2 := by
        unfold diagonalHeatMultiplier; fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
      simpa [diagonalHeatMultiplier] using this
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      have h1 := diagonalHeatMultiplier_pos c t (μ k)
      have h2 : diagonalHeatMultiplier c t (μ k) ≤ 1 :=
        (le_abs_self _).trans (abs_diagonalHeatMultiplier_le hc ht _)
      rw [Real.norm_of_nonneg (by positivity)]
      have : (diagonalHeatMultiplier c t (μ k) - 1) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (by positivity) this
  rw [tsum_zero] at hlim
  have h2 : Tendsto (fun t => ‖diagonalCalc V μ (diagonalHeatMultiplier c t) x - x‖ ^ 2) (𝓝[≥] 0) (𝓝 0) :=
    hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => (hsq t ht).symm)
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

include hH in
/-- **The generator of the diagonal heat semigroup is `−T`**: for `0 ≤ c ≤ μₖ` and `x` in the domain
of `T`, `(e^{−tT} x − x)/t → −T x` as `t → 0⁺`. -/
theorem tendsto_diagonalCalc_diagonalHeatMultiplier_sub_div (hc : 0 ≤ c) (hμ : ∀ k, c ≤ μ k)
    (x : (diagonalOperator hH.OrthogonalFamily μ).domain) :
    Tendsto (fun t => t⁻¹ • (diagonalCalc V μ (diagonalHeatMultiplier c t) (x : E) - x)) (𝓝[>] 0)
      (𝓝 (-diagonalOperator hH.OrthogonalFamily μ x)) := by
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => hc.trans (hμ k)
  have hTx : ∀ k, (V k).starProjection (diagonalOperator hH.OrthogonalFamily μ x) =
      μ k • (V k).starProjection (x : E) :=
    fun k => starProjection_diagonalOperator hH.OrthogonalFamily _ x k
  have hdom : Summable fun k => ‖μ k • (V k).starProjection (x : E)‖ ^ 2 := mem_diagonalDomain.1 x.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ t, 0 < t → ‖t⁻¹ • (diagonalCalc V μ (diagonalHeatMultiplier c t) (x : E) - (x : E)) -
      -diagonalOperator hH.OrthogonalFamily μ x‖ ^ 2 =
      ∑' k, (t⁻¹ * (Real.exp (-(t * μ k)) - 1) + μ k) ^ 2 * ‖(V k).starProjection (x : E)‖ ^ 2 :=
    fun t ht => by
    refine ((hasSum_norm_sq_starProjection_of_isHilbertSum hH _).congr_fun fun k => ?_).tsum_eq.symm
    rw [map_sub, map_neg, map_smul, map_sub, hTx, starProjection_diagonalCalc hH _
      (abs_diagonalHeatMultiplier_le hc ht.le), diagonalHeatMultiplier, max_eq_left (hμ k)]
    rw [show t⁻¹ • (Real.exp (-(t * μ k)) • (V k).starProjection (x : E) -
        (V k).starProjection (x : E)) - -(μ k • (V k).starProjection (x : E)) =
        (t⁻¹ * (Real.exp (-(t * μ k)) - 1) + μ k) • (V k).starProjection (x : E) by module,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hlim : Tendsto (fun t => ∑' k, (t⁻¹ * (Real.exp (-(t * μ k)) - 1) + μ k) ^ 2 *
      ‖(V k).starProjection (x : E)‖ ^ 2) (𝓝[>] 0) (𝓝 (∑' _ : ι, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k =>
      ‖μ k • (V k).starProjection (x : E)‖ ^ 2) hdom (fun k => ?_) ?_
    · have := (((tendsto_exp_neg_mul_sub_one_div (μ k)).add_const (μ k)).pow 2).mul_const
        (‖(V k).starProjection (x : E)‖ ^ 2)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
      have hb := abs_inv_mul_exp_sub_one_add_le ht (hμ0 k)
      rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (hμ0 k)]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2) (by positivity)
  rw [tsum_zero] at hlim
  have h2 : Tendsto (fun t => ‖t⁻¹ • (diagonalCalc V μ (diagonalHeatMultiplier c t) (x : E) - (x : E)) -
      -diagonalOperator hH.OrthogonalFamily μ x‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
    hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => (hsq t ht).symm)
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

include hH in
/-- **Conversely**, if `(e^{−tT} x − x)/t → y` as `t → 0⁺`, then `x` lies in the domain of `T` and
`T x = −y`. -/
theorem mem_graph_diagonalOperator_of_tendsto (hc : 0 ≤ c) (hμ : ∀ k, c ≤ μ k) {x y : E}
    (h : Tendsto (fun t => t⁻¹ • (diagonalCalc V μ (diagonalHeatMultiplier c t) x - x)) (𝓝[>] 0) (𝓝 y)) :
    (x, -y) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph := by
  have hproj : ∀ k, (V k).starProjection (-y) = μ k • (V k).starProjection x := fun k => by
    have h1 := ((V k).starProjection.continuous.tendsto y).comp h
    have h2 : Tendsto (fun t : ℝ => (t⁻¹ * (Real.exp (-(t * μ k)) - 1)) • (V k).starProjection x)
        (𝓝[>] 0) (𝓝 ((-μ k) • (V k).starProjection x)) :=
      (tendsto_exp_neg_mul_sub_one_div _).smul_const _
    have heq : (fun t : ℝ => (V k).starProjection (t⁻¹ • (diagonalCalc V μ (diagonalHeatMultiplier c t) x -
        x))) =ᶠ[𝓝[>] 0] fun t : ℝ => (t⁻¹ * (Real.exp (-(t * μ k)) - 1)) • (V k).starProjection x := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [map_smul, map_sub, starProjection_diagonalCalc hH _ (abs_diagonalHeatMultiplier_le hc ht.le),
        diagonalHeatMultiplier, max_eq_left (hμ k)]
      module
    have hlim := tendsto_nhds_unique (h1.congr' heq) h2
    rw [map_neg, hlim, neg_smul, neg_neg]
  refine (mem_graph_diagonalOperator_iff μ hH).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hH (-y)).summable.congr fun k => by rw [hproj]

/-- The multiplier `λ ↦ max(λ, c) e^{−t max(λ, c)}` of `T e^{−tT}`. -/
def diagonalSmoothingMultiplier (c t lam : ℝ) : ℝ := max lam c * Real.exp (-(t * max lam c))

/-- `|λ e^{−tλ}| ≤ (e t)⁻¹` on `λ ≥ 0`, from `s e^{−s} ≤ e^{−1}`. -/
theorem abs_diagonalSmoothingMultiplier_le (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (lam : ℝ) :
    |diagonalSmoothingMultiplier c t lam| ≤ (Real.exp 1 * t)⁻¹ := by
  have hm : 0 ≤ max lam c := hc.trans (le_max_right _ _)
  rw [diagonalSmoothingMultiplier, abs_of_nonneg (mul_nonneg hm (Real.exp_pos _).le)]
  have h := Real.mul_exp_neg_le_exp_neg_one (t * max lam c)
  rw [Real.exp_neg 1] at h
  rw [mul_inv, show (Real.exp 1)⁻¹ * t⁻¹ = (Real.exp 1)⁻¹ / t by ring, le_div_iff₀ ht]
  linarith [h, show max lam c * Real.exp (-(t * max lam c)) * t =
    t * max lam c * Real.exp (-(t * max lam c)) by ring]

include hH in
/-- **The diagonal heat semigroup is smoothing**: for `t > 0`, `e^{−tT} x` lies in the domain of
`T`, with `T e^{−tT} x` the functional calculus at `λ e^{−tλ}`, of norm at most `(e t)⁻¹ ‖x‖`. -/
theorem mem_graph_diagonalCalc_diagonalHeatMultiplier (hc : 0 ≤ c) (hμ : ∀ k, c ≤ μ k) {t : ℝ} (ht : 0 < t)
    (x : E) :
    (diagonalCalc V μ (diagonalHeatMultiplier c t) x, diagonalCalc V μ (diagonalSmoothingMultiplier c t) x) ∈
      (diagonalOperator hH.OrthogonalFamily μ).graph := by
  have hproj : ∀ k, (V k).starProjection (diagonalCalc V μ (diagonalSmoothingMultiplier c t) x) =
      μ k • (V k).starProjection (diagonalCalc V μ (diagonalHeatMultiplier c t) x) := fun k => by
    rw [starProjection_diagonalCalc hH _ (abs_diagonalSmoothingMultiplier_le hc ht),
      starProjection_diagonalCalc hH _ (abs_diagonalHeatMultiplier_le hc ht.le), smul_smul,
      diagonalSmoothingMultiplier, diagonalHeatMultiplier, max_eq_left (hμ k)]
  refine (mem_graph_diagonalOperator_iff μ hH).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hH
    (diagonalCalc V μ (diagonalSmoothingMultiplier c t) x)).summable.congr fun k => by rw [hproj]

include hH in
/-- `‖T e^{−tT} x‖ ≤ (e t)⁻¹ ‖x‖`. -/
theorem norm_diagonalCalc_diagonalSmoothingMultiplier_le (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖diagonalCalc V μ (diagonalSmoothingMultiplier c t) x‖ ≤ (Real.exp 1 * t)⁻¹ * ‖x‖ :=
  norm_diagonalCalc_le hH _ (abs_diagonalSmoothingMultiplier_le hc ht) x

end ClassicalAnalysis
