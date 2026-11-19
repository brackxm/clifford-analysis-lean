/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.SolidHarmonicFourier
public import ClassicalAnalysis.DistributionTheory.TemperedProduct

/-!
# `T*_{s,Q}` as a function, and its products with solid harmonics

On a finite-dimensional real inner product space `V` of dimension `d ≥ 1`, for solid harmonics `Q`,
`R` of degrees `p`, `r`, the normalized distribution `T*_{s,Q}` of
`ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean` is, for `Re s > −d − p`, the locally integrable
function `π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q(x)`; its product with `R` is the function
`π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q(x)R(x)` on the larger half-plane `Re s > −d − p − r`, by
analytic continuation in `s` [BDKD05bb, §3]:

* `solidWeightFunctional_apply_of_bound`, `differentiableOn_solidWeightFunctional_of_bound`
  (`ClassicalAnalysis/Fourier/SolidHarmonicFourier.lean`, of which the solid-harmonic forms are corollaries)
  — `∫ |x|^s Q φ` for a continuous `Q` with `|Q(x)| ≤ C|x|ᵖ`, holomorphic on `Re s > −d − p`;
* `IsSolidHarmonic.isFunctionDist_solidHarmonicTStar` — `T*_{s,Q}` as a function;
* `IsSolidHarmonic.isFunctionDist_solidMul_solidHarmonicTStar` — `R·T*_{s,Q}` as a function, for
  every `s` with `Re s > −d − p − r`;
* `solidHarmonicTStar_sum` — `T*_{s,Q}` is linear in `Q`;
  `IsSolidHarmonic.isFunctionDist_fourier_solidHarmonicTStar` — `F[T*_{s,Q}]` as a function.

Two printed claims of [BDKD05bb, §5.2] fail on the line:

* `exists_not_tendsto_poissonPower`, `not_forall_exists_tendsto_poissonPower_printed` —
  `∫ x₀/(x₀² + |x|²)^{(m+1)/2+p} φ(x) dx` diverges as `x₀ → 0+` for `p ≥ 1` and a bump `φ` equal to
  `1` near `0`: [BDKD05bb, Lemma 5.2] fails;
* `not_integrable_inv` — `1/x` is not integrable on `ℝ`: the Hilbert kernel of the line is not in
  `L₁`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace ContDiff

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ## `T*_{s,Q}` as a function and its products with solid harmonics -/

/-- **`T*_{s,Q}` is the function `π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q(x)`** for `Re s > −d − p`. -/
theorem IsSolidHarmonic.isFunctionDist_solidHarmonicTStar {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {s : ℂ} (h : -(finrank ℝ V : ℝ) - p < s.re) :
    IsFunctionDist (solidHarmonicTStar V Q p s)
      (fun x => radialNormalizer V (s + 2 * p) * ((‖x‖ : ℂ) ^ s * (Q x : ℂ))) := fun φ => by
  obtain ⟨C, hC0, hC⟩ := hQ.exists_abs_le
  have hi := integrable_cpow_norm_mul_of_bound hQ.contDiff.continuous hC0 hC
    (s := s) (by linarith) φ
  refine ⟨(hi.const_mul (radialNormalizer V (s + 2 * p))).congr
    (Eventually.of_forall fun x => by simp only; ring), ?_⟩
  rw [hQ.solidHarmonicTStar_apply_of_lt h, ← integral_const_mul]
  simp only [mul_assoc]

omit [MeasurableSpace V] [BorelSpace V] in
/-- A product of solid harmonics is bounded by `C|x|^{p+r}`. -/
theorem IsSolidHarmonic.exists_abs_mul_le {p r : ℕ} {Q R : V → ℝ} (hQ : IsSolidHarmonic p Q)
    (hR : IsSolidHarmonic r R) : ∃ C, 0 ≤ C ∧ ∀ x, |Q x * R x| ≤ C * ‖x‖ ^ (p + r) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hQ.exists_abs_le
  obtain ⟨C₂, hC₂, h₂⟩ := hR.exists_abs_le
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun x => ?_⟩
  rw [abs_mul, pow_add]
  calc |Q x| * |R x| ≤ (C₁ * ‖x‖ ^ p) * (C₂ * ‖x‖ ^ r) :=
        mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * (‖x‖ ^ p * ‖x‖ ^ r) := by ring

/-- **`R·T*_{s,Q}` is the function `π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q(x)R(x)`** for
`Re s > −d − p − r`, `Q`, `R` solid harmonics of degrees `p`, `r`: both sides are holomorphic in
`s` on the half-plane and agree where `T*_{s,Q}` is a function. -/
theorem IsSolidHarmonic.isFunctionDist_solidMul_solidHarmonicTStar [Nontrivial V] {p r : ℕ}
    {Q R : V → ℝ} (hQ : IsSolidHarmonic p Q) (hR : IsSolidHarmonic r R) {s : ℂ}
    (h : -(finrank ℝ V : ℝ) - p - r < s.re) :
    IsFunctionDist (solidMul V R (solidHarmonicTStar V Q p s))
      (fun x => radialNormalizer V (s + 2 * p) * ((‖x‖ : ℂ) ^ s * ((Q x * R x : ℝ) : ℂ))) :=
      fun φ => by
  obtain ⟨C, hC0, hC⟩ := hQ.exists_abs_mul_le hR
  have hcont : Continuous fun x => Q x * R x := hQ.contDiff.continuous.mul hR.contDiff.continuous
  have hi : Integrable (fun x => (‖x‖ : ℂ) ^ s * ((Q x * R x : ℝ) : ℂ) * φ x) :=
    integrable_cpow_norm_mul_of_bound hcont hC0 hC (s := s) (by push_cast; linarith) φ
  refine ⟨(hi.const_mul (radialNormalizer V (s + 2 * p))).congr
    (Eventually.of_forall fun x => by simp only; ring), ?_⟩
  -- the identity theorem on the half-plane `Re s > −d − p − r`
  set U : Set ℂ := {s | -(finrank ℝ V : ℝ) - (p + r : ℕ) < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have hRφ : ∀ x, schwartzMul R φ x = (R x : ℂ) * φ x :=
    schwartzMul_apply hR.hasTemperateGrowth_ofReal φ
  set F : ℂ → ℂ := fun s => solidHarmonicTStar V Q p s (schwartzMul R φ) with hF
  set G : ℂ → ℂ := fun s => radialNormalizer V (s + 2 * p) *
    solidWeightFunctional (fun x => Q x * R x) (p + r) s φ with hG
  have hFd : DifferentiableOn ℂ F U :=
    (hQ.differentiable_solidHarmonicTStar (schwartzMul R φ)).differentiableOn
  have hGd : DifferentiableOn ℂ G U :=
    (((differentiable_radialNormalizer (V := V)).comp
      (differentiable_id.add_const (2 * (p : ℂ)))).differentiableOn).mul
      (differentiableOn_solidWeightFunctional_of_bound hcont hC0 hC φ)
  have hd := finrank_pos_real (V := V)
  -- a point where `T*_{s,Q}` is a function
  set s₀ : ℂ := (0 : ℂ) with hs₀
  have hs₀U : s₀ ∈ U := by
    simp only [hU, hs₀, mem_ofPred_eq, Complex.zero_re]; push_cast; linarith
  have hev : F =ᶠ[𝓝 s₀] G := by
    have hW : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) - p < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hW.mem_nhds (show s₀ ∈ {s : ℂ | -(finrank ℝ V : ℝ) - p < s.re} by
      simp only [hs₀, mem_ofPred_eq, Complex.zero_re]; linarith)] with s hs
    simp only [hF, hG]
    rw [hQ.solidHarmonicTStar_apply_of_lt hs, solidWeightFunctional_apply_of_bound hcont hC0 hC
      (by have : -(finrank ℝ V : ℝ) - p < s.re := hs; push_cast; linarith)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hRφ]
    push_cast
    ring
  have heq := (hFd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hGd.analyticOnNhd hUo)
    hUc hs₀U hev (show s ∈ U by simp only [hU, mem_ofPred_eq]; push_cast; linarith)
  simp only [hF, hG] at heq
  rw [solidMul_apply, heq, solidWeightFunctional_apply_of_bound hcont hC0 hC
    (by push_cast; linarith), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  ring


/-- **`F[T*_{s,Q}]` is the function `(−i)ᵖ π^{−s/2}/Γ(−s/2) |ξ|^{−s−d−2p} Q(ξ)`** for `Re s < −p`. -/
theorem IsSolidHarmonic.isFunctionDist_fourier_solidHarmonicTStar [Nontrivial V] {p : ℕ}
    {Q : V → ℝ} (hQ : IsSolidHarmonic p Q) {s : ℂ} (h : s.re < -(p : ℝ)) :
    IsFunctionDist (𝓕 (solidHarmonicTStar V Q p s))
      (fun x => (-Complex.I) ^ p * radialNormalizer V (-s - finrank ℝ V) *
        ((‖x‖ : ℂ) ^ (-s - finrank ℝ V - 2 * p) * (Q x : ℂ))) := by
  rw [hQ.fourier_solidHarmonicTStar]
  have hre : (-s - (finrank ℝ V : ℂ) - 2 * p).re = -s.re - finrank ℝ V - 2 * p := by simp
  refine ((hQ.isFunctionDist_solidHarmonicTStar (s := -s - finrank ℝ V - 2 * p)
    (by rw [hre]; linarith)).smul _).congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [show -s - (finrank ℝ V : ℂ) - 2 * p + 2 * p = -s - finrank ℝ V by ring]
  ring

/-- **`T*_{s,Q}` is linear in `Q`**: `T*_{s,∑ₖcₖQₖ} = ∑ₖ cₖT*_{s,Qₖ}` for solid harmonics of one
degree, every complex `s`. -/
theorem solidHarmonicTStar_sum [Nontrivial V] {ι : Type*} (I : Finset ι) {p : ℕ}
    {Q : ι → V → ℝ} (hQ : ∀ k, IsSolidHarmonic p (Q k)) {S : V → ℝ} (hS : IsSolidHarmonic p S)
    (c : ι → ℝ) (hsum : ∀ x, S x = ∑ k ∈ I, c k * Q k x) (σ : ℂ) :
    solidHarmonicTStar V S p σ = ∑ k ∈ I, (c k : ℂ) • solidHarmonicTStar V (Q k) p σ := by
  ext φ
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine eq_of_eqOn_real_Ioo (f := fun σ => solidHarmonicTStar V S p σ φ)
    (g := fun σ => ∑ k ∈ I, (c k : ℂ) * solidHarmonicTStar V (Q k) p σ φ)
    (hS.differentiable_solidHarmonicTStar φ)
    (Differentiable.fun_sum fun k _ => ((hQ k).differentiable_solidHarmonicTStar φ).const_mul _)
    (a := 0) (b := 1) one_pos (fun x hx _ => ?_) σ
  have hd := finrank_pos_real (V := V)
  have hx' : -(finrank ℝ V : ℝ) - p < (x : ℂ).re := by
    simp only [Complex.ofReal_re]; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith
  rw [hS.solidHarmonicTStar_apply_of_lt hx']
  simp_rw [(hQ _).solidHarmonicTStar_apply_of_lt hx']
  have hint : ∀ k, Integrable (fun y => (‖y‖ : ℂ) ^ (x : ℂ) * (Q k y : ℂ) * φ y) := fun k => by
    obtain ⟨C, hC0, hC⟩ := (hQ k).exists_abs_le
    exact integrable_cpow_norm_mul_of_bound (hQ k).contDiff.continuous hC0 hC (by linarith) φ
  rw [show (fun y => (‖y‖ : ℂ) ^ (x : ℂ) * (S y : ℂ) * φ y) =
      fun y => ∑ k ∈ I, (c k : ℂ) * ((‖y‖ : ℂ) ^ (x : ℂ) * (Q k y : ℂ) * φ y) by
    funext y; rw [hsum y]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring,
    integral_finsetSum _ fun k _ => (hint k).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  ring

/-- **`T*_{s,−Q} = −T*_{s,Q}`**, the case of `solidHarmonicTStar_sum` with one term. -/
theorem IsSolidHarmonic.solidHarmonicTStar_neg [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) (σ : ℂ) :
    solidHarmonicTStar V (fun x => -Q x) p σ = -solidHarmonicTStar V Q p σ := by
  have hQ' : IsSolidHarmonic p (fun x => -Q x) :=
    ⟨hQ.contDiff.neg, fun t x => by rw [hQ.homogeneous]; ring, by
      rw [show (fun x => -Q x) = -Q from rfl, InnerProductSpace.laplacian_neg, hQ.harmonic,
        neg_zero]⟩
  rw [solidHarmonicTStar_sum (I := (Finset.univ : Finset Unit)) (Q := fun _ => Q) (fun _ => hQ) hQ'
    (fun _ => -1) (fun x => by simp) σ]
  simp only [Finset.univ_unique, Finset.sum_singleton, Complex.ofReal_neg, Complex.ofReal_one]
  exact neg_one_smul ℂ (solidHarmonicTStar V Q p σ)

/-! ## Two printed claims that fail -/

/-- **The generalized Poisson kernel `x₀/(x₀² + |x|²)^{(d+1)/2+p}` has no distributional limit as
`x₀ → 0+` for `p ≥ 1`**: against a bump `φ ≥ 0` equal to `1` on the unit ball the pairing is at
least `K x₀^{−2p}`, `K > 0`, for `0 < x₀ ≤ 1` (the integral over the ball of radius `x₀`). -/
theorem exists_not_tendsto_poissonPower [Nontrivial V] {p : ℕ} (hp : 1 ≤ p) :
    ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ¬ ∃ L : ℝ,
      Tendsto (fun x₀ : ℝ => ∫ x, x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-((finrank ℝ V : ℝ) + 1 + 2 * p) / 2) *
        φ x) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨φ, hφ, hcs, h0, h1⟩ : ∃ φ : V → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ ∀ x, ‖x‖ ≤ 1 → φ x = 1 :=
    let f : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
    ⟨f, f.contDiff, f.hasCompactSupport, fun _ => f.nonneg,
      fun _ hx => f.one_of_mem_closedBall (by simpa using hx)⟩
  refine ⟨φ, hφ, hcs, fun ⟨L, hL⟩ => ?_⟩
  set d : ℝ := (finrank ℝ V : ℝ) with hd_def
  set s : ℝ := (d + 1 + 2 * p) / 2 with hs
  have hd : 0 < d := finrank_pos_real
  set B : ℝ := (volume (Metric.ball (0 : V) 1)).toReal
  have hB : 0 < B := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  set K : ℝ := (2 : ℝ) ^ (-s) * B
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos two_pos _) hB
  -- the lower bound
  have hlow : ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ 1 →
      K * x₀ ^ (-(2 * (p : ℝ))) ≤ ∫ x, x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(d + 1 + 2 * p) / 2) * φ x := by
    intro x₀ hx₀ hx₁
    set g : V → ℝ := fun x => x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(d + 1 + 2 * p) / 2) * φ x
    have hgc : Continuous g := by
      refine (continuous_const.mul ?_).mul hφ.continuous
      exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
        Or.inl (add_pos_of_pos_of_nonneg (pow_pos hx₀ 2) (sq_nonneg _)).ne'
    have hgi : Integrable g := hgc.integrable_of_hasCompactSupport (hcs.mul_left)
    have hg0 : 0 ≤ᵐ[volume] g := Eventually.of_forall fun x =>
      mul_nonneg (mul_nonneg hx₀.le (Real.rpow_nonneg (by positivity) _)) (h0 x)
    calc K * x₀ ^ (-(2 * (p : ℝ))) = ∫ _ in Metric.ball (0 : V) x₀, x₀ * (2 * x₀ ^ 2) ^ (-s) := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.addHaar_ball_of_pos _ _ hx₀,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          have e1 : (2 * x₀ ^ 2) ^ (-s) = 2 ^ (-s) * x₀ ^ (-2 * s) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast x₀ 2,
              ← Real.rpow_mul hx₀.le]
            congr 2; push_cast; ring
          have e2 : x₀ ^ (finrank ℝ V) * x₀ * x₀ ^ (-2 * s) = x₀ ^ (-(2 * (p : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add_one hx₀.ne', ← Real.rpow_add hx₀]
            congr 1; simp only [hs, hd_def]; ring
          rw [e1, ← e2]
          simp only [K, B]
          ring
      _ ≤ ∫ x in Metric.ball (0 : V) x₀, g x := by
          refine setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
            hgi.integrableOn measurableSet_ball fun x hx => ?_
          have hx' : ‖x‖ < x₀ := by simpa using hx
          have key : (2 * x₀ ^ 2) ^ (-s) ≤ (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(d + 1 + 2 * p) / 2) := by
            rw [show -(d + 1 + 2 * (p : ℝ)) / 2 = -s by rw [hs]; ring]
            refine Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg (pow_pos hx₀ 2)
              (sq_nonneg _)) (by nlinarith [norm_nonneg x]) ?_
            rw [hs]
            have : (0 : ℝ) ≤ p := p.cast_nonneg
            linarith
          simp only [g, h1 x (le_of_lt (lt_of_lt_of_le hx' hx₁)), mul_one]
          exact mul_le_mul_of_nonneg_left key hx₀.le
      _ ≤ ∫ x, g x := setIntegral_le_integral hgi hg0
  have hinf : Tendsto (fun x₀ : ℝ => K * x₀ ^ (-(2 * (p : ℝ)))) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by
      have h1p : (1 : ℝ) ≤ p := (by exact_mod_cast hp)
      linarith)).const_mul_atTop hK
  have hev : ∀ᶠ x₀ in 𝓝[>] (0 : ℝ), K * x₀ ^ (-(2 * (p : ℝ))) ≤
      ∫ x, x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(d + 1 + 2 * p) / 2) * φ x := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with x₀ hx₀ hx₁
    exact hlow x₀ hx₀ hx₁.2.le
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ hev hinf) L hL

/-- **[BDKD05bb, Lemma 5.2] as printed fails**: the pairing of `x₀/(x₀² + |x|²)^{(m+1)/2+p}` with a
test function need not converge as `x₀ → 0+`, already for `m = p = 1`. -/
theorem not_forall_exists_tendsto_poissonPower_printed :
    ¬ ∀ m p : ℕ, 0 < m → ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ L : ℝ, Tendsto (fun x₀ : ℝ => ∫ x, x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^
        (-((finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) + 1 + 2 * p) / 2) * φ x) (𝓝[>] 0) (𝓝 L) :=
  fun h => by
    obtain ⟨φ, hφ, hcs, hn⟩ := exists_not_tendsto_poissonPower (V := EuclideanSpace ℝ (Fin 1))
      (p := 1) le_rfl
    exact hn (h 1 1 one_pos φ hφ hcs)

/-- **`1/x` is not integrable on the line**: the Hilbert kernel `(1/π)/x` of `ℝ` is not in `L₁`. -/
theorem not_integrable_inv : ¬ Integrable (fun x : ℝ => x⁻¹) := fun h =>
  not_integrableOn_Ioi_inv (a := 0) h.integrableOn

end ClassicalAnalysis
